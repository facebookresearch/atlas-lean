/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.CountableRankSpectrum
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Tests for operators on spaces of countable dimension

An operator on a nonzero complex vector space of at most countable dimension has a complex number
`c` such that `φ - c` is not bijective. The bound on the dimension is needed: multiplication by the
variable on the field of rational functions has no such number, so this field has uncountable
dimension.
-/

public section

open Cardinal MathlibExt.LinearAlgebra

namespace MathlibExtTest.LinearAlgebra.CountableRankSpectrum

example {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V] (hV : Module.rank ℂ V ≤ ℵ₀)
    (φ : Module.End ℂ V) : ∃ c : ℂ, ¬ Function.Bijective (φ - algebraMap ℂ (Module.End ℂ V) c) := by
  by_contra! h
  exact not_subsingleton V (subsingleton_of_rank_le_aleph0 φ h hV)

/-- Multiplication by the variable minus a constant is bijective on rational functions. -/
theorem bijective_X_sub_C (c : ℂ) :
    Function.Bijective (LinearMap.mulLeft ℂ (RatFunc.X : RatFunc ℂ) -
      algebraMap ℂ (Module.End ℂ (RatFunc ℂ)) c) := by
  have hne : (RatFunc.X : RatFunc ℂ) - RatFunc.C c ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).2 (Polynomial.X_sub_C_ne_zero c)
  have h (x : RatFunc ℂ) : (LinearMap.mulLeft ℂ (RatFunc.X : RatFunc ℂ) -
      algebraMap ℂ (Module.End ℂ (RatFunc ℂ)) c) x = (RatFunc.X - RatFunc.C c) * x := by
    rw [LinearMap.sub_apply, LinearMap.mulLeft_apply, Module.algebraMap_end_apply, sub_mul,
      RatFunc.smul_eq_C_mul]
  refine ⟨fun x y hxy ↦ mul_left_cancel₀ hne (by rwa [h, h] at hxy), fun y ↦
    ⟨(RatFunc.X - RatFunc.C c)⁻¹ * y, ?_⟩⟩
  rw [h, mul_inv_cancel_left₀ hne]

example : ℵ₀ < Module.rank ℂ (RatFunc ℂ) := by
  by_contra! h
  exact not_subsingleton (RatFunc ℂ)
    (subsingleton_of_rank_le_aleph0 (LinearMap.mulLeft ℂ RatFunc.X) bijective_X_sub_C h)

end MathlibExtTest.LinearAlgebra.CountableRankSpectrum
