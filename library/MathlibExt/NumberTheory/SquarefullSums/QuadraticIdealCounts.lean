/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.EulerEstimates
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A uniform estimate for the class number

Use one small ideal in each class and apply the exponent 3/2 bound
over just those ideals.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open Finset NumberField Real

namespace Imaginary

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

include E

omit [Fact p.Prime] in
/-- Specialize `NumberField.exists_ideal_in_class_of_norm_le` to discriminant −4p. -/
private theorem small_representative (C : ClassGroup (𝓞 K)) :
    ∃ I : nonZeroDivisors (Ideal (𝓞 K)), ClassGroup.mk0 I = C ∧
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ 2 * √p := by
  obtain ⟨I, hi, h⟩ := exists_ideal_in_class_of_norm_le C
  refine ⟨I, hi, h.trans ?_⟩
  have hc := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [E.degree] at hc
  have hpow : (4 / π) ^ InfinitePlace.nrComplexPlaces K ≤ 2 := by
    have hle : 4 / π ≤ 2 := (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three])
    exact (pow_le_pow_left₀ (by positivity) hle _).trans
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show
        InfinitePlace.nrComplexPlaces K ≤ 1 by omega)).trans_eq (pow_one _))
  rw [E.degree, E.disc]
  push_cast
  rw [mul_neg, abs_neg, abs_of_nonneg (by positivity), Real.sqrt_mul (by norm_num)]
  rw [show √4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
  norm_num [Nat.factorial]
  nlinarith [mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg (p : ℝ))]

private theorem classNumber_le :
    (classNumber K : ℝ) ≤ correction ^ 2 * (2 * √p) ^ (3 / 2 : ℝ) := by
  classical
  choose I hc hI using E.small_representative
  let f (c : ClassGroup (𝓞 K)) : Ideal (𝓞 K) := I c
  have hf : Function.Injective f := by
    intro c d h
    exact (hc c).symm.trans ((congrArg ClassGroup.mk0 (Subtype.ext h : I c = I d)).trans (hc d))
  have hs : ∀ J ∈ univ.image f, J ≠ 0 ∧ Ideal.absNorm J ≤ ⌊2 * √p⌋₊ := by
    intro J hj
    obtain ⟨c, -, rfl⟩ := mem_image.mp hj
    exact ⟨nonZeroDivisors.coe_ne_zero (I c), Nat.le_floor (hI c)⟩
  have h := E.sum_three_halves_le _ _ hs
  rw [sum_image hf.injOn] at h
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← div_le_iff₀ (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
  refine le_trans ?_ h
  rw [classNumber, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun c _ => Real.rpow_le_rpow_of_nonpos
    (by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors (I c)) (hI c) (by norm_num)

/-- For p prime and the quadratic field `E` of discriminant −4p, its class
number h satisfies h²√p ≤ 8 · correction⁴ · p², by
`NumberField.exists_ideal_in_class_of_norm_le` and `sum_three_halves_le`. -/
theorem classNumber_sq_mul_sqrt_le :
    (classNumber K : ℝ) ^ 2 * √p ≤ 8 * correction ^ 4 * (p : ℝ) ^ 2 := by
  have h := pow_le_pow_left₀ (by positivity) E.classNumber_le 2
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
    show 3 / 2 * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  refine (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans_eq ?_
  calc
    _ = 8 * correction ^ 4 * (√p ^ 2) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity)]

end Imaginary

end MathlibExt.NumberTheory.SquarefullSums
