/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergSpectralGapSelbergUpperBoundWanted
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Tests for Selberg's bound on the spectral-gap constant

Consequences of `MathlibExt.NumberTheory.SelbergSpectralGap.selbergUpperBound_wanted`: the
eigenvalue form of Selberg's theorem for every congruence subgroup, applied to the principal
congruence subgroup `Γ(5)` and to `Γ₀(4)`, and the strict improvement on the trivial bound `1/2`.
-/

namespace MathlibExtTest.NumberTheory.SelbergSpectralGapSelbergUpperBoundWanted

open MathlibExt.NumberTheory.SelbergSpectralGap
open scoped MatrixGroups

/-- Every congruence subgroup has no eigenvalue in `(0, 3/16)`. -/
private theorem three_sixteenths_le {Γ : Subgroup SL(2, ℤ)} (hΓ : IsCongruenceSubgroup Γ)
    {lam : ℝ} (hlam : IsEigenvalue Γ lam) (hpos : 0 < lam) : 3 / 16 ≤ lam := by
  by_contra h
  have hlt : lam < 1 / 4 := by linarith [lt_of_not_ge h]
  have h1 := (sqrt_le_selbergConstant hΓ hlam hpos hlt).trans selbergUpperBound_wanted
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 4 - lam by linarith)
  nlinarith [Real.sqrt_nonneg (1 / 4 - lam)]

/-- The principal congruence subgroup `Γ(N)`, `N > 0`, is a congruence subgroup. -/
private theorem isCongruenceSubgroup_Gamma {N : ℕ} (hN : 0 < N) :
    IsCongruenceSubgroup (CongruenceSubgroup.Gamma N) := by
  refine ⟨N, hN, fun γ hγ => ?_⟩
  have h00 := (ZMod.intCast_eq_intCast_iff _ _ N).mpr (hγ 0 0)
  have h01 := (ZMod.intCast_eq_intCast_iff _ _ N).mpr (hγ 0 1)
  have h10 := (ZMod.intCast_eq_intCast_iff _ _ N).mpr (hγ 1 0)
  have h11 := (ZMod.intCast_eq_intCast_iff _ _ N).mpr (hγ 1 1)
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), Int.cast_one, Int.cast_zero]
    at h00 h01 h10 h11
  exact CongruenceSubgroup.Gamma_mem.mpr ⟨h00, h01, h10, h11⟩

/-- `Γ₀(N)`, `N > 0`, is a congruence subgroup. -/
private theorem isCongruenceSubgroup_Gamma0 {N : ℕ} (hN : 0 < N) :
    IsCongruenceSubgroup (CongruenceSubgroup.Gamma0 N) := by
  refine ⟨N, hN, fun γ hγ => ?_⟩
  have h := (ZMod.intCast_eq_intCast_iff _ _ N).mpr (hγ 1 0)
  simp only [Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), Int.cast_zero] at h
  exact CongruenceSubgroup.Gamma0_mem.mpr h

/-- Selberg's theorem for the principal congruence subgroup of level `5`. -/
example (lam : ℝ) (hlam : IsEigenvalue (CongruenceSubgroup.Gamma 5) lam) :
    lam ≤ 0 ∨ 3 / 16 ≤ lam := by
  rcases le_or_gt lam 0 with h | h
  · exact Or.inl h
  · exact Or.inr (three_sixteenths_le (isCongruenceSubgroup_Gamma (by norm_num)) hlam h)

/-- Selberg's theorem for `Γ₀(4)`: no eigenvalue lies in `(0, 3/16)`. -/
example (lam : ℝ) (hlam : IsEigenvalue (CongruenceSubgroup.Gamma0 4) lam) :
    ¬ (0 < lam ∧ lam < 3 / 16) := fun h =>
  absurd (three_sixteenths_le (isCongruenceSubgroup_Gamma0 (by norm_num)) hlam h.1)
    (not_le.mpr h.2)

/-- The gap parameter of `Γ(5)` is at most `1/4`. -/
example : exceptionalGap (CongruenceSubgroup.Gamma 5) ≤ 1 / 4 :=
  (exceptionalGap_le_selbergConstant (isCongruenceSubgroup_Gamma (by norm_num))).trans
    selbergUpperBound_wanted

/-- Selberg's bound strictly improves the elementary bound `selbergConstant ≤ 1/2`. -/
example : selbergConstant < 1 / 2 :=
  lt_of_le_of_lt selbergUpperBound_wanted (by norm_num)

end MathlibExtTest.NumberTheory.SelbergSpectralGapSelbergUpperBoundWanted
