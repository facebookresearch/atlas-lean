/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRCyclePermEGFQEqExp

/-!
# Tests for the cycle-weighted generating function

For cycle length three, check the empty permutation, one cycle, two cycles,
and a degree that admits no such permutations.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianRCyclePermEGFQEqExp

open MetaMathlibExt PowerSeries

private theorem threeCycleEGF :
    permExcedanceCycleEGF (IsRCyclePerm 3) (2 : ℚ) 5 =
      subst (X ^ 3) (rescale 5 (exp ℚ)) := by
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hτ : 1 ≠ τ := by decide
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hτ, Fintype.card_perm, Fintype.card_fin]
    decide
  have h0 : excedanceCount 2 (1 : Equiv.Perm (Fin 2)) = 0 := by decide
  have h1 : excedanceCount 2 τ = 1 := by decide
  have hw : (∑ σ : Equiv.Perm (Fin 2), (2 : ℚ) ^ excedanceCount 2 σ) = 3 := by
    rw [hu, Finset.sum_pair hτ, h0, h1]
    norm_num
  rw [rCyclePermEGF_q_eq_exp 2 5 3 (by decide)]
  change subst (C (5 : ℚ) * (C ((((3 : ℕ).factorial : ℚ)⁻¹) •
    ((2 : ℚ) * ∑ σ : Equiv.Perm (Fin 2), (2 : ℚ) ^ excedanceCount 2 σ)) * X ^ 3)) _ = _
  rw [hw, rescale_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X' (5 : ℚ)) (HasSubst.X_pow (by decide)),
    subst_smul (HasSubst.X_pow (by decide)), subst_X (HasSubst.X_pow (by decide)),
    smul_eq_C_mul]
  norm_num [Nat.factorial, smul_eq_mul]

example : coeff 0 (permExcedanceCycleEGF (IsRCyclePerm 3) (2 : ℚ) 5) = 1 := by
  rw [threeCycleEGF, coeff_subst_X_pow (by decide)]
  norm_num [coeff_rescale, coeff_exp]

example : coeff 3 (permExcedanceCycleEGF (IsRCyclePerm 3) (2 : ℚ) 5) = 5 := by
  rw [threeCycleEGF, coeff_subst_X_pow (by decide)]
  norm_num [coeff_rescale, coeff_exp]

example : coeff 4 (permExcedanceCycleEGF (IsRCyclePerm 3) (2 : ℚ) 5) = 0 := by
  rw [threeCycleEGF, coeff_subst_X_pow (by decide)]
  norm_num

example : coeff 6 (permExcedanceCycleEGF (IsRCyclePerm 3) (2 : ℚ) 5) = 25 / 2 := by
  rw [threeCycleEGF, coeff_subst_X_pow (by decide)]
  norm_num [coeff_rescale, coeff_exp, Nat.factorial]

-- The uniform-cycle theorem specializes to transpositions.
example (x : ℚ) :
    permExcedanceCycleEGF (IsRCyclePerm 2) x 1 =
      PowerSeries.subst
        (PowerSeries.C (((Nat.factorial 2 : ℚ)⁻¹) •
          (x * ∑ σ : Equiv.Perm (Fin (2 - 1)), x ^ excedanceCount (2 - 1) σ)) *
          PowerSeries.X ^ 2)
        (PowerSeries.exp ℚ) :=
  rCyclePermEGF_eq_exp x 2 (by decide)

-- The empty permutation contributes the constant coefficient.
example : PowerSeries.coeff 0
    (permExcedanceCycleEGF (IsRCyclePerm 3) (2 : ℚ) 1) = 1 := by
  rw [coeff_permExcedanceCycleEGF]
  have hp : IsRCyclePerm 3 0 (1 : Equiv.Perm (Fin 0)) := fun i => Fin.elim0 i
  simp [Finset.univ_unique, Finset.filter_singleton, hp, excedanceCount]

-- The unique transposition has excedance weight two and exponential coefficient one.
example : PowerSeries.coeff 2
    (permExcedanceCycleEGF (IsRCyclePerm 2) (2 : ℚ) 1) = 1 := by
  rw [coeff_permExcedanceCycleEGF]
  have h : (∑ σ ∈ Finset.univ.filter (IsRCyclePerm 2 2),
      (2 : ℚ) ^ excedanceCount 2 σ) = 2 := by decide +kernel
  simp only [one_pow, mul_one]
  rw [h]
  norm_num

-- No permutation of three points has all cycles of length two.
example : PowerSeries.coeff 3
    (permExcedanceCycleEGF (IsRCyclePerm 2) (2 : ℚ) 1) = 0 := by
  rw [coeff_permExcedanceCycleEGF]
  have h : (∑ σ ∈ Finset.univ.filter (IsRCyclePerm 2 3),
      (2 : ℚ) ^ excedanceCount 3 σ) = 0 := by decide +kernel
  simp only [one_pow, mul_one]
  rw [h]
  norm_num

-- The two circular permutations of three points have total excedance weight six.
example : PowerSeries.coeff 3
    (permExcedanceCycleEGF (IsRCyclePerm 3) (2 : ℚ) 1) = 1 := by
  rw [coeff_permExcedanceCycleEGF]
  have h : (∑ σ ∈ Finset.univ.filter (IsRCyclePerm 3 3),
      (2 : ℚ) ^ excedanceCount 3 σ) = 6 := by decide +kernel
  simp only [one_pow, mul_one]
  rw [h]
  norm_num [Nat.factorial]

end MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianRCyclePermEGFQEqExp
