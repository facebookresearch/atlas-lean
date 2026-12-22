/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.IntegerPrimary.FiniteDetection
public import MathlibExt.Algebra.Module.IntegerPrimary.FiniteGeneration

/-!
# Original ring-coefficient annihilators of native integer primary support

Native annihilator membership is characterized by the original finite power
kernels. Finite generation earns an actual integer power in the annihilator.
For exhaustive finite coprime support, scalar annihilation is detected on all
components by applying the original additive scalar action as an integer-linear
map. The original coefficient ring may be noncommutative and have zero divisors.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace Submodule

universe u v w

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

/-- An original ring coefficient annihilates primary support exactly when it kills every stage. -/
theorem integerPrimary_mem_annihilator_iff_stages (p : ℤ) (a : R) :
    a ∈ Module.annihilator R (integerPrimaryOverRing R M p) ↔
      ∀ r : ℕ, ∀ x : (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker, a • (x : M) = 0 := by
  rw [Module.mem_annihilator]
  constructor
  · intro h r x
    exact congrArg Subtype.val (h (integerPrimaryStageInclusion R M p r x))
  · intro h x
    obtain ⟨r, hr⟩ := integerPrimaryOverRing_exists_power R M p x
    exact Subtype.ext (h r ⟨x, hr⟩)

/-- The native primary annihilator is the intersection of the actual finite-stage annihilators. -/
theorem integerPrimary_annihilator_eq_iInf_stages (p : ℤ) :
    Module.annihilator R (integerPrimaryOverRing R M p) =
      ⨅ r : ℕ, Module.annihilator R (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker := by
  ext a
  rw [integerPrimary_mem_annihilator_iff_stages]
  simp only [Ideal.mem_iInf, Module.mem_annihilator]
  constructor
  · intro h r x
    exact Subtype.ext (h r x)
  · intro h r x
    exact congrArg Subtype.val (h r x)

/-- A finitely generated original primary submodule has a genuine integer-power annihilator. -/
theorem integerPrimary_fg_exists_annihilator (p : ℤ) (S : Submodule R M) (hS : S.FG)
    (hP : S ≤ integerPrimaryOverRing R M p) :
    ∃ r : ℕ, p ^ r ∈ Module.annihilator ℤ S := by
  obtain ⟨r, hr⟩ := integerPrimary_fg_exists_annihilation R M p S hS hP
  refine ⟨r, Module.mem_annihilator.2 ?_⟩
  intro x
  exact Subtype.ext (hr x x.property)

/-- Actual scalar annihilation is detected on exhaustive finite original primary supports. -/
theorem integerPrimary_finite_scalar_zero_iff {ι : Type w} [DecidableEq ι]
    (S : Finset ι) (p : ι → ℤ)
    (hp : (S : Set ι).Pairwise (fun i j => IsCoprime (p i) (p j)))
    (hM : ∀ x : M, (∏ i ∈ S, p i) • x = 0) (a : R) :
    (∀ x : M, a • x = 0) ↔
      ∀ i ∈ S, ∀ x ∈ integerPrimaryOverRing R M (p i), a • x = 0 := by
  have H := integerPrimary_finite_map_zero_iff ℤ S p hp hM
    (DistribSMul.toAddMonoidHom M a).toIntLinearMap
  simpa only [LinearMap.ext_iff, LinearMap.zero_apply,
    integerPrimaryOverRingMap_eq_zero_iff, AddMonoidHom.coe_toIntLinearMap] using H

end Submodule
