"""Tests for zero-dependency C++20/AVX-512F native DLL and differential parity vs Python."""

from __future__ import annotations

import hashlib
import random
import sys

from typeconfguard import (
    BoundarySpec,
    CapGrade,
    Conf,
    EffTree,
    LockGrade,
    RuntimePayload,
    SecLabel,
    Taint,
    certify_effect_tree_ref,
    check_boundary,
    get_native_core,
)
from typeconfguard.ir import U64_MAX, pack_boundary_flags


def test_native_avx512_active_and_sha256_fips_vector() -> None:
    core = get_native_core()
    if sys.platform == "win32":
        assert core.has_avx512f() is True
    else:
        assert isinstance(core.has_avx512f(), bool)
    assert (
        core.sha256_hex(b"abc")
        == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    )
    msg = b"TypeConfGuard v1.0.0 canonical policy payload"
    assert core.sha256_hex(msg) == hashlib.sha256(msg).hexdigest()


def test_native_boundary_batch_4099_fuzz_parity() -> None:
    core = get_native_core()
    rng = random.Random(42)
    n = 4099  # non-multiple of 8 to exercise AVX-512F + scalar tail
    exp_tags: list[int] = []
    act_tags: list[int] = []
    flags: list[int] = []
    py_expected: list[int] = []

    for i in range(n):
        et = rng.randint(0, 10)
        at = et if (i % 3 != 0) else (et + 1)
        spec = BoundarySpec(
            expected_tag=et,
            sink_label=SecLabel(Conf(rng.randint(0, 1)), Taint(rng.randint(0, 1))),
            forbid_reentrant=bool(rng.randint(0, 1)),
        )
        locked = bool(rng.randint(0, 1))
        payload = RuntimePayload(
            actual_tag=at,
            payload_label=SecLabel(Conf(rng.randint(0, 1)), Taint(rng.randint(0, 1))),
            is_reentrant=bool(rng.randint(0, 1)),
            payload_value=i,
        )
        exp_tags.append(et)
        act_tags.append(at)
        flags.append(pack_boundary_flags(spec, locked, payload))
        py_expected.append(1 if check_boundary(spec, locked, payload) else 0)

    admitted, cpp_out = core.check_boundary_batch(exp_tags, act_tags, flags)
    assert cpp_out == py_expected
    assert admitted == sum(py_expected)


def test_native_cap_pom_and_mul_batch_highbit_and_overflow() -> None:
    core = get_native_core()
    rng = random.Random(99)
    n = 1031
    rm = [rng.getrandbits(64) for _ in range(n)]
    bm = [rm[i] | rng.getrandbits(64) if i % 2 == 0 else rng.getrandbits(64) for i in range(n)]
    rc = [rng.randint(0, 1000) for _ in range(n)]
    bc = [rng.randint(0, 1000) for _ in range(n)]

    passed, cpp_out = core.verify_cap_pom_batch(rm, rc, bm, bc)
    py_out = [1 if CapGrade(rm[i], rc[i]).le(CapGrade(bm[i], bc[i])) else 0 for i in range(n)]
    assert cpp_out == py_out
    assert passed == sum(py_out)

    # Check saturating uint64 cost overflow fails closed in cap_mul_batch
    mul_passed, mul_out = core.verify_cap_mul_batch(
        [0x01, 0x01],
        [U64_MAX - 2, 3],
        [0x02, 0x02],
        [10, 4],
        [0x03, 0x03],
        [U64_MAX, 7],
    )
    assert mul_out == [0, 1]
    assert mul_passed == 1


def test_native_effect_tree_cost_overflow_and_residual_leaf() -> None:
    core = get_native_core()
    # Residual leaf pushes cost to uint64 overflow -> must fail closed!
    overflow_tree = EffTree.node(
        1,
        CapGrade(0x01, U64_MAX - 1),
        [EffTree.leaf(CapGrade(0x02, 5), LockGrade.span(2, 2))],
        LockGrade.span(1, 1),
    )
    verdict = core.verify_effect_tree(overflow_tree, CapGrade(0x03, U64_MAX))
    assert verdict["cost_overflow"] is True
    assert verdict["cap_ok"] is False
    assert verdict["overall_ok"] is False

    # Deep multi-branch tree parity
    tree = EffTree.node(
        10,
        CapGrade(0x01, 2),
        [
            EffTree.node(
                11,
                CapGrade(0x02, 3),
                [EffTree.leaf(CapGrade(0x04, 1), LockGrade.span(4, 5))],
                LockGrade.span(2, 3),
            ),
            EffTree.leaf(CapGrade(0x08, 4), LockGrade.span(2, 2)),
        ],
        LockGrade.span(1, 1),
    )
    budget = CapGrade(0x0F, 6)
    py_res = certify_effect_tree_ref(budget, tree)
    cpp_res = core.verify_effect_tree(tree, budget)
    assert cpp_res["summary_mask"] == py_res.summary.mask == 0x0F
    assert cpp_res["summary_cost"] == py_res.summary.cost == 6
    assert cpp_res["cap_ok"] == py_res.cap_ok is True
    assert cpp_res["lock_ok"] == py_res.lock_ok is True
    assert cpp_res["overall_ok"] == py_res.overall_ok is True
