"""4-Way Semantic-Fidelity Verifier & Fail-Closed Certificate Auditor.

Verifies 100% bit-exact parity across:
  1. Pure-Init Lean 4.37.0 golden vectors (`artifacts/golden_vectors.json` + `.sha256`),
  2. Zero-dependency C++20/AVX-512F native DLL (`typeconfguard_core.dll`),
  3. Pure-Python reference + Z3 SMT mirror,
  4. Live Small-Step Real-vs-Ideal Attacker VM & Ungraded Erasure Oracle.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

from typeconfguard.attacker_vm import run_real_vs_ideal_trace, verify_erasure_oracle
from typeconfguard.effect_checker import (
    certify_effect_tree_ref,
    check_boundary,
    check_ifc_flow,
    z3_verify_vector,
)
from typeconfguard.ir import (
    BoundarySpec,
    CapGrade,
    Conf,
    EffTree,
    HostState,
    RuntimePayload,
    SecLabel,
    Taint,
    TypeConfCert,
    canonical_json_bytes,
    pack_boundary_flags,
)
from typeconfguard.native_bridge import NativeCore, get_native_core


def default_golden_paths() -> tuple[Path, Path]:
    repo_root = Path(__file__).resolve().parents[2]
    art = repo_root / "artifacts"
    return art / "golden_vectors.json", art / "golden_vectors.json.sha256"


def verify_cert(
    cert: TypeConfCert,
    *,
    core: NativeCore | None = None,
    verify_z3: bool = True,
) -> dict[str, Any]:
    """Fail-closed verifier for a `TypeConfCert` across Python, C++20/AVX-512F, Z3, and Erasure."""
    native = core if core is not None else get_native_core()
    payload_bytes = canonical_json_bytes(cert.payload_dict())
    py_sha = hashlib.sha256(payload_bytes).hexdigest()
    cpp_sha = native.sha256_hex(payload_bytes)

    if not cert.sha256_digest or cert.sha256_digest != py_sha or cert.sha256_digest != cpp_sha:
        return {
            "ok": False,
            "tamper_detected": True,
            "sha256_ok": False,
            "cpp_ok": False,
            "z3_ok": False,
            "erasure_ok": False,
            "expected_sha256": py_sha,
            "actual_sha256": cert.sha256_digest,
            "reason": "ATK-12: Certificate SHA-256 digest mismatch (fail-closed)",
        }

    ref_chk = certify_effect_tree_ref(cert.cap_budget, cert.effect_tree)
    cpp_chk = native.verify_effect_tree(cert.effect_tree, cert.cap_budget)
    erasure = verify_erasure_oracle(cert.effect_tree, cert.cap_budget, cert.sample_path)

    cpp_matches_ref = (
        cpp_chk["summary_mask"] == ref_chk.summary.mask
        and cpp_chk["summary_cost"] == ref_chk.summary.cost
        and cpp_chk["cap_ok"] == ref_chk.cap_ok
        and cpp_chk["lock_ok"] == ref_chk.lock_ok
        and cpp_chk["overall_ok"] == ref_chk.overall_ok
        and not cpp_chk["cost_overflow"]
    )
    cert_fields_consistent = (
        cert.summary_cap == ref_chk.summary
        and cert.cap_ok == ref_chk.cap_ok
        and cert.lock_ok == ref_chk.lock_ok
    )

    z3_ok = True
    if verify_z3:
        dummy_payload = RuntimePayload(
            actual_tag=cert.boundary_spec.expected_tag,
            payload_label=cert.boundary_spec.sink_label,
            is_reentrant=False,
            payload_value=0,
        )
        z3_res = z3_verify_vector(
            cert.boundary_spec, False, dummy_payload, cert.cap_budget, cert.effect_tree
        )
        z3_ok = (
            z3_res["cap_ok"] == ref_chk.cap_ok
            and z3_res["lock_ok"] == ref_chk.lock_ok
            and z3_res["tree_cap_mask"] == ref_chk.summary.mask
            and z3_res["tree_cap_cost"] == ref_chk.summary.cost
        )

    all_ok = (
        cpp_matches_ref
        and cert_fields_consistent
        and z3_ok
        and ref_chk.overall_ok
        and erasure.erasure_match
    )
    reason = None
    if not all_ok:
        if not cert_fields_consistent:
            reason = "Certificate cached summary/flags disagree with recomputed effect tree"
        elif not cpp_matches_ref:
            reason = "C++20 native verifier disagreed with Python reference"
        elif not z3_ok:
            reason = "Z3 SMT mirror disagreed with Python reference"
        elif not ref_chk.cap_ok:
            reason = "Effect tree capability/cost summary exceeds CapGrade budget"
        elif not ref_chk.lock_ok:
            reason = "Effect tree violates strict ascending LockGrade order"
        elif not erasure.erasure_match:
            reason = "Grade-erasure commutation check failed on sample_path"

    return {
        "ok": all_ok,
        "tamper_detected": False,
        "sha256_ok": True,
        "cpp_ok": cpp_matches_ref,
        "z3_ok": z3_ok,
        "erasure_ok": erasure.erasure_match,
        "summary_mask": ref_chk.summary.mask,
        "summary_cost": ref_chk.summary.cost,
        "cap_ok": ref_chk.cap_ok,
        "lock_ok": ref_chk.lock_ok,
        "reason": reason,
    }


def verify_golden_vectors(
    json_path: Path | str | None = None,
    sha_path: Path | str | None = None,
    *,
    core: NativeCore | None = None,
    strict: bool = False,
) -> dict[str, Any]:
    """Verify SHA-256 integrity and 100% 4-way bit-exact parity over all Lean golden vectors."""
    default_json, default_sha = default_golden_paths()
    jpath = Path(json_path) if json_path is not None else default_json
    spath = Path(sha_path) if sha_path is not None else default_sha
    native = core if core is not None else get_native_core()

    if not jpath.exists() or not spath.exists():
        msg = f"ATK-12: Missing golden vectors or sha256 file ({jpath}, {spath})"
        if strict:
            raise FileNotFoundError(msg)
        return {
            "passed": False,
            "sha256_ok": False,
            "tamper_detected": True,
            "error": msg,
            "vector_count": 0,
            "parity_matches": 0,
            "mismatches": [],
        }

    raw_bytes = jpath.read_bytes()
    sha_text = spath.read_text(encoding="utf-8").strip()
    expected_sha = sha_text.split()[0] if sha_text else ""
    py_sha = hashlib.sha256(raw_bytes).hexdigest()
    cpp_sha = native.sha256_hex(raw_bytes)

    if not expected_sha or py_sha != expected_sha or cpp_sha != expected_sha:
        msg = (
            f"ATK-12: Golden vector SHA-256 mismatch (expected={expected_sha}, "
            f"py={py_sha}, cpp={cpp_sha})"
        )
        if strict:
            raise ValueError(msg)
        return {
            "passed": False,
            "sha256_ok": False,
            "tamper_detected": True,
            "error": msg,
            "sha256_expected": expected_sha,
            "sha256_python": py_sha,
            "sha256_cpp": cpp_sha,
            "vector_count": 0,
            "parity_matches": 0,
            "mismatches": [],
        }

    doc = json.loads(raw_bytes.decode("utf-8"))
    vectors: list[dict[str, Any]] = doc["vectors"]

    # Batch-check all boundaries and all CapGrade POMs through AVX-512F SIMD path too
    exp_tags: list[int] = []
    act_tags: list[int] = []
    packed_flags: list[int] = []
    parsed_items: list[
        tuple[dict[str, Any], BoundarySpec, bool, RuntimePayload, CapGrade, EffTree]
    ] = []

    for vec in vectors:
        b = vec["boundary"]
        spec = BoundarySpec(
            expected_tag=int(b["expected_tag"]),
            sink_label=SecLabel(Conf(int(b["sink_conf"])), Taint(int(b["sink_taint"]))),
            forbid_reentrant=bool(b["forbid_reentrant"]),
        )
        locked = bool(b["locked"])
        payload = RuntimePayload(
            actual_tag=int(b["actual_tag"]),
            payload_label=SecLabel(Conf(int(b["payload_conf"])), Taint(int(b["payload_taint"]))),
            is_reentrant=bool(b["is_reentrant"]),
            payload_value=int(b["payload_value"]),
        )
        cap_budget = CapGrade.from_dict(vec["cap_budget"])
        tree = EffTree.from_dict(vec["tree"])

        exp_tags.append(spec.expected_tag)
        act_tags.append(payload.actual_tag)
        packed_flags.append(pack_boundary_flags(spec, locked, payload))
        parsed_items.append((vec, spec, locked, payload, cap_budget, tree))

    _, cpp_boundary_flags = native.check_boundary_batch(exp_tags, act_tags, packed_flags)

    mismatches: list[dict[str, Any]] = []
    parity_matches = 0
    vm_emulation_passes = 0

    for idx, (vec, spec, locked, payload, cap_budget, tree) in enumerate(parsed_items):
        lean_exp = vec["expected"]
        sample_path = [int(x) for x in vec["sample_path"]]

        # Oracle 2: C++20/AVX-512F DLL
        cpp_b_ok = bool(cpp_boundary_flags[idx])
        cpp_tree = native.verify_effect_tree(tree, cap_budget)
        _, cpp_pom_vec = native.verify_cap_pom_batch(
            [cpp_tree["summary_mask"]],
            [cpp_tree["summary_cost"]],
            [cap_budget.mask],
            [cap_budget.cost],
        )
        cpp_pom_ok = bool(cpp_pom_vec[0])

        # Oracle 3: Pure-Python reference + Z3 SMT
        py_ifc_ok = check_ifc_flow(payload.payload_label, spec.sink_label)
        py_b_ok = check_boundary(spec, locked, payload)
        py_tree = certify_effect_tree_ref(cap_budget, tree)
        z3_res = z3_verify_vector(spec, locked, payload, cap_budget, tree)

        # Oracle 4: Live Small-Step Real-vs-Ideal Attacker VM & Ungraded Erasure Oracle
        vm_res = run_real_vs_ideal_trace(
            spec,
            [payload],
            initial_state=HostState(state_hash=100, locked=locked, step_count=0),
        )
        vm_b_ok = vm_res.real_outcomes[0].kind == "accepted"
        erasure_res = verify_erasure_oracle(tree, cap_budget, sample_path)
        if vm_res.emulation_exact and vm_res.zero_trap_mutation:
            vm_emulation_passes += 1

        cpp_overall = (
            cpp_b_ok and cpp_tree["cap_ok"] and cpp_tree["lock_ok"] and erasure_res.erasure_match
        )
        py_overall = py_b_ok and py_tree.cap_ok and py_tree.lock_ok and erasure_res.erasure_match

        checks = {
            "ifc_flow_ok": (lean_exp["ifc_flow_ok"] == py_ifc_ok == z3_res["ifc_flow_ok"]),
            "boundary_ok": (
                lean_exp["boundary_ok"] == cpp_b_ok == py_b_ok == z3_res["boundary_ok"] == vm_b_ok
            ),
            "cap_ok": (
                lean_exp["cap_ok"]
                == cpp_tree["cap_ok"]
                == cpp_pom_ok
                == py_tree.cap_ok
                == z3_res["cap_ok"]
            ),
            "lock_ok": (
                lean_exp["lock_ok"] == cpp_tree["lock_ok"] == py_tree.lock_ok == z3_res["lock_ok"]
            ),
            "tree_cap_mask": (
                lean_exp["tree_cap_mask"]
                == cpp_tree["summary_mask"]
                == py_tree.summary.mask
                == z3_res["tree_cap_mask"]
            ),
            "tree_cap_cost": (
                lean_exp["tree_cap_cost"]
                == cpp_tree["summary_cost"]
                == py_tree.summary.cost
                == z3_res["tree_cap_cost"]
            ),
            "erasure_match": lean_exp["erasure_match"] == erasure_res.erasure_match,
            "erased_ops": lean_exp["erased_ops"] == erasure_res.erased_ops,
            "overall_ok": lean_exp["overall_ok"] == cpp_overall == py_overall,
            "vm_real_ideal_exact": vm_res.emulation_exact and vm_res.zero_trap_mutation,
        }

        if all(checks.values()):
            parity_matches += 1
        else:
            mismatches.append(
                {
                    "id": vec["id"],
                    "failed_fields": [k for k, v in checks.items() if not v],
                    "lean": lean_exp,
                    "cpp": {"boundary_ok": cpp_b_ok, **cpp_tree},
                    "z3": z3_res,
                }
            )

    passed = len(mismatches) == 0 and parity_matches == len(vectors)
    result = {
        "passed": passed,
        "sha256_ok": True,
        "tamper_detected": False,
        "error": None if passed else f"{len(mismatches)} parity mismatches detected",
        "sha256_expected": expected_sha,
        "sha256_python": py_sha,
        "sha256_cpp": cpp_sha,
        "avx512f_active": native.has_avx512f(),
        "vector_count": len(vectors),
        "parity_matches": parity_matches,
        "parity_rate": parity_matches / len(vectors) if vectors else 0.0,
        "vm_emulation_passes": vm_emulation_passes,
        "mismatches": mismatches,
    }
    if strict and not passed:
        raise AssertionError(f"4-way verification failed: {mismatches}")
    return result
