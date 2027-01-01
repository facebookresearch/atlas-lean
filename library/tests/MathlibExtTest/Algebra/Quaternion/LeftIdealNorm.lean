/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Quaternion.LeftIdealNorm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Quaternion

namespace QuaternionAlgebra

/-- The zero submodule has reduced norm `0`: its only element has reduced norm `0`. -/
example : leftIdealNorm (⊥ : Submodule ℤ ℍ[ℚ,-1,-1]) = 0 :=
  leftIdealNorm_eq_of_span_eq le_rfl (by simp)

/-- The lattice `ℤ · 1` has reduced norm `1`: its elements `n` have reduced norms `n²`, and `1` is
one of them. -/
example : leftIdealNorm (1 : Submodule ℤ ℍ[ℚ,-1,-1]) = 1 := by
  refine leftIdealNorm_eq_of_span_eq zero_le_one (le_antisymm ?_ ?_)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, rfl⟩ := Submodule.mem_one.1 hx
    exact Submodule.mem_span_singleton.2 ⟨n ^ 2, by simp [sq]⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.subset_span ⟨1, Submodule.mem_one.2 ⟨1, by simp⟩, by simp⟩)

/-- Reduced norms need not be integers: the lattice `ℤ · ½` has elements `n / 2` of reduced norm
`n² / 4`, so its reduced norm is `¼`. -/
example : leftIdealNorm (Submodule.span ℤ {((1 / 2 : ℚ) : ℍ[ℚ,-1,-1])}) = 1 / 4 := by
  refine leftIdealNorm_eq_of_span_eq (by norm_num) (le_antisymm ?_ ?_)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.1 hx
    refine Submodule.mem_span_singleton.2 ⟨n ^ 2, ?_⟩
    simp
    ring
  · exact (Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.subset_span ⟨_, Submodule.mem_span_singleton_self _, by simp; norm_num⟩)

/-- The lattice spanned by `1 + i` and `1 - i` in `ℍ[ℚ,-1,-1]` has reduced norm `2`: the
reduced norm of `m (1 + i) + n (1 - i)` is `2 (m² + n²)`, and `1 + i` has reduced norm `2`. -/
example : leftIdealNorm
    (Submodule.span ℤ {(⟨1, 1, 0, 0⟩ : ℍ[ℚ,-1,-1]), ⟨1, -1, 0, 0⟩}) = 2 := by
  refine leftIdealNorm_eq_of_span_eq zero_le_two (le_antisymm ?_ ?_)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, n, rfl⟩ := Submodule.mem_span_pair.1 hx
    refine Submodule.mem_span_singleton.2 ⟨m ^ 2 + n ^ 2, ?_⟩
    have hx' : m • (⟨1, 1, 0, 0⟩ : ℍ[ℚ,-1,-1]) + n • ⟨1, -1, 0, 0⟩ =
        ⟨(m + n : ℤ), (m - n : ℤ), 0, 0⟩ := by
      ext <;> simp [sub_eq_add_neg]
    rw [hx']
    simp
    ring
  · exact (Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.subset_span ⟨⟨1, 1, 0, 0⟩, Submodule.subset_span (by simp), by simp; norm_num⟩)

/-- Every submodule is related to itself, through `γ = 1`. -/
example (I : Submodule ℤ ℍ[ℚ,-1,-1]) : LeftIdealEquivalent I I :=
  ⟨1, isUnit_one, by rw [LinearMap.mulRight_one, Submodule.map_id]⟩

/-- Right multiplication by `2` relates `ℤ · 1` to its image `ℤ · 2`. -/
example : LeftIdealEquivalent (1 : Submodule ℤ ℍ[ℚ,-1,-1])
    ((1 : Submodule ℤ ℍ[ℚ,-1,-1]).map (LinearMap.mulRight ℤ (2 : ℍ[ℚ,-1,-1]))) :=
  ⟨2, map_ofNat (algebraMap ℚ ℍ[ℚ,-1,-1]) 2 ▸
    (IsUnit.mk0 (2 : ℚ) two_ne_zero).map (algebraMap ℚ ℍ[ℚ,-1,-1]), rfl⟩

end QuaternionAlgebra
