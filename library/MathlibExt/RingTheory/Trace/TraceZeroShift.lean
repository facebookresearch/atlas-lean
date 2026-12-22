/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Trace.Basic

/-!
# Shifting by a scalar to make the trace vanish

For a field extension `L / K` whose degree `finrank K L` is nonzero in `K` (so `L / K` is finite),
every `x : L` has a unique `a : K` with `Tr_{L/K}(x - a) = 0` (namely `a = Tr(x) / [L : K]`).

## Main declarations

* `Algebra.existsUnique_trace_sub_algebraMap_eq_zero`
-/

@[expose] public section

open Module

namespace Algebra

/-- If `[L : K] ≠ 0` in `K`, then for each `x : L` there is a unique `a : K` with
`Tr_{L/K}(x - a) = 0`. -/
theorem existsUnique_trace_sub_algebraMap_eq_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hn : (finrank K L : K) ≠ 0)
    (x : L) : ∃! a : K, Algebra.trace K L (x - algebraMap K L a) = 0 := by
  use (finrank K L : K)⁻¹ * Algebra.trace K L x
  refine ⟨?_, ?_⟩
  · dsimp only
    have h : Algebra.trace K L (algebraMap K L ((finrank K L : K)⁻¹ * Algebra.trace K L x)) =
        Algebra.trace K L x := by
      rw [Algebra.trace_algebraMap, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    rw [map_sub, h, sub_self]
  · intro a ha
    have h : Algebra.trace K L (algebraMap K L a) = Algebra.trace K L x := by
      rw [map_sub, sub_eq_zero] at ha
      exact ha.symm
    rw [Algebra.trace_algebraMap, nsmul_eq_mul] at h
    have h2 : a = (finrank K L : K)⁻¹ * ((finrank K L : K) * a) := by
      rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    rw [h2, h]

end Algebra
