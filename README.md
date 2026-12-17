<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="typeconfguard-frontier — Verified Results Overview" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal & Tools](https://jordanendres.com/systems#math-abstract) · `Systems & Hardware Verifiers` · Related: [`bpfcert-frontier`](https://github.com/inSeas0n/bpfcert-frontier) · [`kernelguard-frontier`](https://github.com/inSeas0n/kernelguard-frontier) · [`datalog-guard-frontier`](https://github.com/inSeas0n/datalog-guard-frontier) · [Agent Index](llms.txt) · [Full Catalog](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

> **Preprint (8 pp, CC-BY-4.0):** [Monograph & BibTeX](https://jordanendres.com/papers/typeconfguard-frontier) · [Preprint PDF](https://jordanendres.com/papers/typeconfguard-frontier.pdf) · TeX in [`paper/`](paper/main.tex)

# TypeConfGuard (`v1.0.0`)

**Proof-Carrying MCP & Smart-Contract Type-Confusion Security, Real–Ideal Emulation & Flexibly Graded Effect Tree Certifier**

[![CI](https://github.com/inSeas0n/typeconfguard-frontier/actions/workflows/ci.yml/badge.svg)](https://github.com/inSeas0n/typeconfguard-frontier/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25315660.svg)](https://doi.org/10.5281/zenodo.25315660)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0_Pure--Init-blue)](lean/lean-toolchain)
[![Theorems](https://img.shields.io/badge/Theorems-78_Zero--Choice-brightgreen)](lean/VerifyAxioms.lean)
[![4-Way Parity](https://img.shields.io/badge/4--Way_Parity-28%2F28_Bit--Exact-success)](artifacts/golden_vectors.json)
[![License](https://img.shields.io/badge/License-MIT_%2F_CC0--1.0-lightgrey)](LICENSE)

`TypeConfGuard` unifies **Real–Ideal Type-Confusion Security** for Model Context Protocol (MCP) tool servers and smart contracts (`arXiv:2611.20298`) with **Flexibly Graded Effect Trees over Typed Partially Ordered Monoids** (`arXiv:2612.04709`) into a proof-carrying security certifier, compiled C++20/AVX-512F boundary engine, drop-in Python shim, CLI, and zero-dependency JSON-RPC 2.0 MCP firewall proxy—running strictly at **0 B GPU**.

---

## Verified Highlights (`v1.0.0`)

| Pillar | Verified Receipt |
| :--- | :--- |
| **Pure-`Init` Lean `4.37.0` Tower** | **78 / 78 theorems** across 5 modules (`0` Mathlib, `0` `sorryAx`, `0` `native_decide`, `0` `bv_decide`, `0` `grind`, **0 `Classical.choice`**, **0 `Quot.sound`**) + **10 / 10** failing `lean/neg/` kernel controls (`rc = 1`) + live Lean certificate emitter |
| **Z3 Symbolic Verification** | **5 / 5** formal laws (`TC1`–`TC5`) SAT anti-vacuity + UNSAT negation; **6 / 6** concrete bug witnesses (`BUG1a`, `BUG1b`, `BUG2`, `BUG3`, `BUG4`, `BUG5`) |
| **4-Way Semantic-Fidelity Parity** | **28 / 28 (100%)** bit-exact parity across Lean `4.37.0` (`golden_vectors.json`, SHA-256 verified) ↔ C++20/AVX-512F DLL ↔ Python/Z3 ↔ Live Small-Step Attacker VM & Ungraded Erasure Oracle + **24 / 24** structured workloads |
| **Read-Only Live MCP Audit** | **100 / 100** live local MCP tool JSON schemas across 10 servers audited strictly read-only (`0` writes), identifying **274** static findings (`14` open schemas, `72` float/int ID ambiguities, `32` privileged exec/write surfaces, `15` polymorphic unions) and synthesizing **100 / 100** certified fail-closed boundary wrappers |
| **AVX-512F Throughput (9800X3D)** | **991.47 Mchecks/s** (`128.14×` vs. Python) for 64-bit `CapGrade` POM and **800.20 Mchecks/s** (`51.45×` vs. Python) for `BoundaryCheck` at `N = 65,536` (`0` parity mismatches) |
| **Adversarial Red-Team Suite** | **12 / 12** exploits (`ATK-01`–`ATK-12`) blocked fail-closed with zero state mutation across **both** `guard_call()` shim and `MCPFirewallProxy` (`-32001`) |

---

## Formal Proof Architecture (`lean/`)

All five modules compile cleanly under `lake -d lean build` with `-D warningAsError=true -D warn.sorry=true -D linter.unusedSimpArgs=true -D linter.unusedVariables=true`:

1. [`IFCLatticeCore.lean`](lean/TypeConfGuard/IFCLatticeCore.lean) — Constructive `SecLabel` (`Conf × Taint`) lattice laws (`TC1`) and `BUG4` untrusted-to-trusted refutation.
2. [`RealIdealEmulation.lean`](lean/TypeConfGuard/RealIdealEmulation.lean) — Runtime `BoundaryCheck`, real vs. ideal small-step transitions, **Single-Step & Multi-Step Real–Ideal Emulation (`TC2`)**, zero-mutation traps, and `BUG1a`/`BUG1b` refutations.
3. [`TypedPOMAlgebra.lean`](lean/TypeConfGuard/TypedPOMAlgebra.lean) — Exact 64-bit `CapGrade` (`Bits 64 × Nat`) POM monotonicity (`TC3a`), `LockGrade` strict ascending deadlock-freedom (`TC3b`), and `BUG3` lock-inversion refutation.
4. [`GradedEffectTrees.lean`](lean/TypeConfGuard/GradedEffectTrees.lean) — Inductive `EffTree` with residual continuation leaves, **every-trace-bounded soundness (`TC4a`)**, **grade-erasure commutation (`TC4b`)**, compositional gate (`TC5`), and `BUG2`/`BUG5` refutations.
5. [`InhabitationAndRefinement.lean`](lean/TypeConfGuard/InhabitationAndRefinement.lean) — Constructive non-vacuity inhabitation witnesses and `evalCertificate_sound` backing [`EmitGoldenVectors.lean`](lean/EmitGoldenVectors.lean).

---

## Quickstart

```powershell
# 1. Install Python dependencies (strictly 0 B GPU)
$env:CUDA_VISIBLE_DEVICES='-1'; $env:PYTHONUTF8='1'
uv sync

# 2. Verify Lean 4.37.0 proof tower, axioms, and golden vectors sequentially
lake -d lean build
lake -d lean env lean -D warningAsError=true -D warn.sorry=true lean/VerifyAxioms.lean
lake -d lean env lean -D warningAsError=true -D warn.sorry=true --run lean/EmitGoldenVectors.lean

# 3. Compile zero-dep C++20/AVX-512F native DLL (Windows VS 2022 BuildTools)
pwsh -NoLogo -NoProfile -NonInteractive -File csrc/build_dll.ps1

# 4. Run 4-way verifier, Z3 proofs, all 3 benchmark cohorts, and pytest
uv run --no-sync typeconfguard verify --strict
uv run --no-sync python proofs/symbolic/verify_typeconfguard_z3.py
uv run --no-sync python bench/run_all_cohorts.py
uv run --no-sync pytest -v
```

### Drop-In Python Shim & MCP Firewall Proxy

```python
from typeconfguard import (
    MCPFirewallProxy,
    audit_mcp_schema,
    guard_call,
    synthesize_boundary_guard,
    verify_cert,
)

wrapper = synthesize_boundary_guard("path/to/tool_schema.json")
assert verify_cert(wrapper.cert)["ok"]

decision = guard_call(wrapper, {"query": "lattice", "top_k": 5})
assert decision.allowed

proxy = MCPFirewallProxy()
proxy.register_tool(wrapper)
```

---

## Repository Layout

- `lean/` — 5-module Pure-`Init` Lean `4.37.0` proof tower, `VerifyAxioms.lean`, `EmitGoldenVectors.lean`, and `lean/neg/neg_01..neg_10.lean`.
- `proofs/symbolic/` — Z3 SMT verification suite (`verify_typeconfguard_z3.py`).
- `csrc/` — Zero-dependency C++20/AVX-512F runtime boundary, 64-bit CapGrade POM, iterative effect-tree/lock-order, and FIPS 180-4 SHA-256 kernel + `build_dll.ps1`.
- `src/typeconfguard/` — IR, MCP/ABI schema auditor & wrapper synthesizer, effect checker & Z3 mirror, live small-step real-vs-ideal attacker VM & erasure oracle, Lean cert emitter, ctypes bridge, 4-way verifier, drop-in shim, CLI, and JSON-RPC 2.0 MCP proxy.
- `bench/` — 3-cohort benchmark runner (`run_all_cohorts.py`) writing [`artifacts/phase1_report.json`](artifacts/phase1_report.json).
- `artifacts/` — Lean-emitted `golden_vectors.json` + `.sha256` and `phase1_report.json`.
- `tests/` — Sequential Lean, Z3, AVX-512F fuzz, VM/proxy/CLI, and 12-attack red-team test suite.

---

## Attribution, Licensing & Disclaimer

- **Author:** Jordan D. Endres, Independent Researcher ([ORCID 0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X) · [jordanendres.com](https://jordanendres.com) · `jdendres93@gmail.com`).
- **AI Assistance Disclosure:** Developed with AI assistance from **Gemini 4 Neon xHigh**; all Lean `4.37.0` theorems, Z3 proofs, C++20/AVX-512F kernels, golden vectors, and benchmark cohorts were mechanically verified end-to-end.
- **Hybrid Licensing:** Source code is licensed under the [MIT License](LICENSE). Formal proof artifacts, golden vectors, and benchmark receipts are dedicated to the public domain under [CC0-1.0](LICENSE-DATA-CC0).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
