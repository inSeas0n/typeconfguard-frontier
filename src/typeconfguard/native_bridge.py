"""ctypes bridge to the zero-dependency C++20/AVX-512F native DLL (`typeconfguard_core.dll`)."""

from __future__ import annotations

import ctypes
import os
from collections.abc import Sequence
from pathlib import Path
from typing import Any

from typeconfguard.ir import CapGrade, EffTree


class _TcgEffNode(ctypes.Structure):
    _fields_ = [
        ("kind", ctypes.c_uint32),
        ("op_id", ctypes.c_uint32),
        ("cap_mask", ctypes.c_uint64),
        ("cap_cost", ctypes.c_uint64),
        ("lock_kind", ctypes.c_uint32),
        ("first_child", ctypes.c_uint32),
        ("lock_lo", ctypes.c_uint64),
        ("lock_hi", ctypes.c_uint64),
        ("child_count", ctypes.c_uint32),
        ("reserved", ctypes.c_uint32),
    ]


class _TcgTreeVerdict(ctypes.Structure):
    _fields_ = [
        ("summary_mask", ctypes.c_uint64),
        ("summary_cost", ctypes.c_uint64),
        ("cap_ok", ctypes.c_uint8),
        ("lock_ok", ctypes.c_uint8),
        ("overall_ok", ctypes.c_uint8),
        ("cost_overflow", ctypes.c_uint8),
        ("reserved", ctypes.c_uint32),
    ]


def default_dll_path() -> Path:
    """Resolve `artifacts/build/typeconfguard_core.dll` portably with env override."""
    env_override = os.environ.get("TYPECONFGUARD_DLL_PATH")
    if env_override:
        return Path(env_override)
    repo_root = Path(__file__).resolve().parents[2]
    return repo_root / "artifacts" / "build" / "typeconfguard_core.dll"


class NativeCore:
    """Wrapper around compiled C++20/AVX-512F `typeconfguard_core.dll`."""

    def __init__(self, dll_path: Path | str | None = None) -> None:
        resolved = Path(dll_path) if dll_path is not None else default_dll_path()
        if not resolved.exists():
            raise FileNotFoundError(
                f"Native TypeConfGuard DLL not found at {resolved}. Compile via csrc/build_dll.ps1."
            )
        self.dll_path = resolved
        self._lib = ctypes.CDLL(str(resolved))
        self._bind_signatures()

    def _bind_signatures(self) -> None:
        lib = self._lib

        lib.tcg_cpu_has_avx512f.argtypes = []
        lib.tcg_cpu_has_avx512f.restype = ctypes.c_int32

        u64_ptr = ctypes.POINTER(ctypes.c_uint64)
        u8_ptr = ctypes.POINTER(ctypes.c_uint8)

        lib.tcg_check_boundary_batch_avx512.argtypes = [
            u64_ptr,
            u64_ptr,
            u64_ptr,
            u8_ptr,
            ctypes.c_size_t,
        ]
        lib.tcg_check_boundary_batch_avx512.restype = ctypes.c_size_t

        lib.tcg_verify_cap_pom_batch_avx512.argtypes = [
            u64_ptr,
            u64_ptr,
            u64_ptr,
            u64_ptr,
            u8_ptr,
            ctypes.c_size_t,
        ]
        lib.tcg_verify_cap_pom_batch_avx512.restype = ctypes.c_size_t

        lib.tcg_verify_cap_mul_batch_avx512.argtypes = [
            u64_ptr,
            u64_ptr,
            u64_ptr,
            u64_ptr,
            u64_ptr,
            u64_ptr,
            u8_ptr,
            ctypes.c_size_t,
        ]
        lib.tcg_verify_cap_mul_batch_avx512.restype = ctypes.c_size_t

        lib.tcg_verify_effect_tree.argtypes = [
            ctypes.POINTER(_TcgEffNode),
            ctypes.c_size_t,
            ctypes.POINTER(ctypes.c_uint32),
            ctypes.c_size_t,
            ctypes.c_uint32,
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.POINTER(_TcgTreeVerdict),
        ]
        lib.tcg_verify_effect_tree.restype = ctypes.c_int32

        lib.tcg_sha256_canonical.argtypes = [
            ctypes.c_char_p,
            ctypes.c_size_t,
            ctypes.c_char_p,
            ctypes.c_char_p,
        ]
        lib.tcg_sha256_canonical.restype = ctypes.c_int32

    def has_avx512f(self) -> bool:
        return int(self._lib.tcg_cpu_has_avx512f()) == 1

    def check_boundary_batch_raw(
        self,
        exp_arr: Any,
        act_arr: Any,
        flg_arr: Any,
        out_arr: Any,
        count: int,
    ) -> int:
        """Zero-copy raw ctypes buffer entrypoint for AVX-512F benchmarking."""
        return int(
            self._lib.tcg_check_boundary_batch_avx512(exp_arr, act_arr, flg_arr, out_arr, count)
        )

    def check_boundary_batch(
        self,
        expected_tags: Sequence[int],
        actual_tags: Sequence[int],
        packed_flags: Sequence[int],
    ) -> tuple[int, list[int]]:
        n = len(expected_tags)
        if len(actual_tags) != n or len(packed_flags) != n:
            raise ValueError("Batch arrays must have equal lengths")
        if n == 0:
            return 0, []
        arr_u64 = ctypes.c_uint64 * n
        arr_u8 = ctypes.c_uint8 * n
        exp_buf = arr_u64(*expected_tags)
        act_buf = arr_u64(*actual_tags)
        flg_buf = arr_u64(*packed_flags)
        out_buf = arr_u8()
        admitted = self.check_boundary_batch_raw(exp_buf, act_buf, flg_buf, out_buf, n)
        return admitted, [int(out_buf[i]) for i in range(n)]

    def verify_cap_pom_batch_raw(
        self,
        rm_arr: Any,
        rc_arr: Any,
        bm_arr: Any,
        bc_arr: Any,
        out_arr: Any,
        count: int,
    ) -> int:
        """Zero-copy raw ctypes buffer entrypoint for CapGrade POM AVX-512F benchmarking."""
        return int(
            self._lib.tcg_verify_cap_pom_batch_avx512(
                rm_arr, rc_arr, bm_arr, bc_arr, out_arr, count
            )
        )

    def verify_cap_pom_batch(
        self,
        req_masks: Sequence[int],
        req_costs: Sequence[int],
        budget_masks: Sequence[int],
        budget_costs: Sequence[int],
    ) -> tuple[int, list[int]]:
        n = len(req_masks)
        if not (len(req_costs) == len(budget_masks) == len(budget_costs) == n):
            raise ValueError("Batch arrays must have equal lengths")
        if n == 0:
            return 0, []
        arr_u64 = ctypes.c_uint64 * n
        arr_u8 = ctypes.c_uint8 * n
        rm_buf = arr_u64(*req_masks)
        rc_buf = arr_u64(*req_costs)
        bm_buf = arr_u64(*budget_masks)
        bc_buf = arr_u64(*budget_costs)
        out_buf = arr_u8()
        passed = self.verify_cap_pom_batch_raw(rm_buf, rc_buf, bm_buf, bc_buf, out_buf, n)
        return passed, [int(out_buf[i]) for i in range(n)]

    def verify_cap_mul_batch(
        self,
        m1: Sequence[int],
        c1: Sequence[int],
        m2: Sequence[int],
        c2: Sequence[int],
        budget_masks: Sequence[int],
        budget_costs: Sequence[int],
    ) -> tuple[int, list[int]]:
        n = len(m1)
        if not (len(c1) == len(m2) == len(c2) == len(budget_masks) == len(budget_costs) == n):
            raise ValueError("Batch arrays must have equal lengths")
        if n == 0:
            return 0, []
        arr_u64 = ctypes.c_uint64 * n
        arr_u8 = ctypes.c_uint8 * n
        out_buf = arr_u8()
        passed = int(
            self._lib.tcg_verify_cap_mul_batch_avx512(
                arr_u64(*m1),
                arr_u64(*c1),
                arr_u64(*m2),
                arr_u64(*c2),
                arr_u64(*budget_masks),
                arr_u64(*budget_costs),
                out_buf,
                n,
            )
        )
        return passed, [int(out_buf[i]) for i in range(n)]

    def verify_effect_tree(self, tree: EffTree, cap_budget: CapGrade) -> dict[str, Any]:
        flat_nodes, child_indices = tree.flatten_for_c()
        n = len(flat_nodes)
        node_arr = (_TcgEffNode * n)()
        for i, d in enumerate(flat_nodes):
            node_arr[i] = _TcgEffNode(
                kind=d["kind"],
                op_id=d["op_id"],
                cap_mask=d["cap_mask"],
                cap_cost=d["cap_cost"],
                lock_kind=d["lock_kind"],
                first_child=d["first_child"],
                lock_lo=d["lock_lo"],
                lock_hi=d["lock_hi"],
                child_count=d["child_count"],
                reserved=0,
            )
        c_cnt = len(child_indices)
        child_arr = (ctypes.c_uint32 * c_cnt)(*child_indices) if c_cnt > 0 else None
        verdict = _TcgTreeVerdict()
        rc = int(
            self._lib.tcg_verify_effect_tree(
                node_arr,
                n,
                child_arr,
                c_cnt,
                0,
                cap_budget.mask,
                cap_budget.cost,
                ctypes.byref(verdict),
            )
        )
        if rc != 0:
            raise RuntimeError(f"tcg_verify_effect_tree failed closed with rc={rc}")
        return {
            "summary_mask": int(verdict.summary_mask),
            "summary_cost": int(verdict.summary_cost),
            "cap_ok": bool(verdict.cap_ok),
            "lock_ok": bool(verdict.lock_ok),
            "overall_ok": bool(verdict.overall_ok),
            "cost_overflow": bool(verdict.cost_overflow),
        }

    def sha256_hex(self, data: bytes) -> str:
        hex_buf = ctypes.create_string_buffer(65)
        rc = int(self._lib.tcg_sha256_canonical(data, len(data), None, hex_buf))
        if rc != 0:
            raise RuntimeError(f"tcg_sha256_canonical failed with rc={rc}")
        raw_val = hex_buf.value
        return bytes(raw_val).decode("ascii")


_CACHED_CORE: NativeCore | None = None


def get_native_core(dll_path: Path | str | None = None) -> NativeCore:
    """Return cached default NativeCore instance (or fresh instance for custom path)."""
    global _CACHED_CORE
    if dll_path is not None:
        return NativeCore(dll_path)
    if _CACHED_CORE is None:
        _CACHED_CORE = NativeCore()
    return _CACHED_CORE
