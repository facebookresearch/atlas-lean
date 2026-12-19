/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.StableIdealGradedProductUnits

/-!
# Scalar annihilation and nilpotent bounds for ideal-power quotients

If the image of `r : k` in `R` lies in `I`, it annihilates every quotient
`I ^ n / I ^ (n + 1)`. If `I ^ N = 0`, all coefficient quotients in ideal
degree at least `N` are zero, and products with output degree at least `N`
vanish. These statements follow from multiplication of ideal powers.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uK uR

namespace Representation.StableIdealPowerProducts

variable (k : Type uK) [CommRing k] {R : Type uR} [CommRing R] [Algebra k R]
  (I : Ideal R)

/-- A scalar whose algebra image lies in `I` annihilates each ideal-power quotient. -/
theorem scalar_graded_zero (r : k) (hr : algebraMap k R r ∈ I)
    (n : ℕ) (x : gradedPiece k I n) : r • x = 0 := by
  refine Submodule.Quotient.induction_on x ?_
  intro x
  change Submodule.Quotient.mk (r • x) = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  change r • (x : R) ∈ I ^ (n + 1)
  rw [Algebra.smul_def]
  have hp : algebraMap k R r * (x : R) ∈ I * I ^ n :=
    Ideal.mul_mem_mul hr x.property
  simpa only [← pow_succ'] using hp

/-- Every scalar in the kernel of the unit coefficient map annihilates the graded pieces. -/
theorem unitKernel_graded_zero (r : k) (hr : r ∈ (unitMap k I).ker)
    (n : ℕ) (x : gradedPiece k I n) : r • x = 0 :=
  scalar_graded_zero k I r ((unitMap_eq_zero k I r).mp hr) n x

/-- An ideal power at or beyond a zero power is zero. -/
theorem power_zero_of_le {N n : ℕ} (hN : I ^ N = ⊥) (hn : N ≤ n) : I ^ n = ⊥ := by
  apply le_bot_iff.mp
  rw [← hN]
  exact Ideal.pow_le_pow_right hn

/-- A coefficient quotient in ideal degree at or beyond a zero power is zero. -/
theorem gradedPiece_zero_of_power_zero {N n : ℕ} (hN : I ^ N = ⊥) (hn : N ≤ n)
    (x : gradedPiece k I n) : x = 0 := by
  refine Submodule.Quotient.induction_on x ?_
  intro x
  apply Submodule.Quotient.mk_eq_zero.mpr
  change (x : R) ∈ I ^ (n + 1)
  have hx : (x : R) = 0 := by
    have hm : (x : R) ∈ I ^ n := x.property
    rw [power_zero_of_le I hN hn] at hm
    exact Submodule.mem_bot.mp hm
  rw [hx]
  exact Ideal.zero_mem _

/-- Ideal-power quotient multiplication is zero when its output degree is at least a
 nilpotence bound. -/
theorem gradedProduct_zero_of_power_zero {N a b : ℕ}
    (hN : I ^ N = ⊥) (hab : N ≤ a + b) : gradedProduct k I a b = 0 := by
  apply LinearMap.ext
  intro x
  exact gradedPiece_zero_of_power_zero k I hN hab (gradedProduct k I a b x)

/-- Any further coefficient map kills a product whose ideal degree has reached nilpotence. -/
theorem map_gradedProduct_zero_of_power_zero {M : Type*} [AddCommGroup M] [Module k M]
    {N a b : ℕ} (hN : I ^ N = ⊥) (hab : N ≤ a + b)
    (f : gradedPiece k I (a + b) →ₗ[k] M) : f.comp (gradedProduct k I a b) = 0 := by
  rw [gradedProduct_zero_of_power_zero k I hN hab, LinearMap.comp_zero]

end Representation.StableIdealPowerProducts
