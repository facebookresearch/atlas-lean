/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.KLPenaltyStationary
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The stationary law of a KL penalty differentiated as a loss: examples

* With the two reward values `0` and `1`, `β = 1`, the reference `(a, 1 - a)` with
  `a = e(e - 2)/(e - 1)²` and `λ = e/(e - 1)`, the law `βq/(λ - r)` and the exponential tilt are
  both `((e - 2)/(e - 1), 1/(e - 1))`: with two distinct reward values the two laws can agree.
* With the three rewards `0, 1, 2`, the uniform reference on three answers and `β = 1`, the two laws
  differ for every admissible `λ`.
* With a constant reward on two answers and the uniform reference, the update vanishes at the logits
  `0`.
* With one answer, the update is `0` at every logit.
* With two answers, the uniform reference, `r = (1, 0)` and `β = 1`, the update vanishes at the
  logits `log(βq/(λ - r))` with `λ = 1 + √2/2`.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.KLPenaltyStationary

open Finset Real Cslib.MachineLearning.VerifiableRewards.KLPenaltyStationary
open Cslib.MachineLearning
open scoped ENNReal

theorem two_lt_exp_one : 2 < exp 1 := by
  have := exp_one_gt_d9
  linarith

/-- The number `a = e(e - 2)/(e - 1)²`. -/
noncomputable def a : ℝ := exp 1 * (exp 1 - 2) / (exp 1 - 1) ^ 2

theorem a_pos : 0 < a := by
  have := two_lt_exp_one
  unfold a
  apply div_pos <;> nlinarith

theorem one_sub_a : 1 - a = 1 / (exp 1 - 1) ^ 2 := by
  have := two_lt_exp_one
  have h : exp 1 - 1 ≠ 0 := by linarith
  unfold a
  field_simp
  ring

/-- The reference law `(a, 1 - a)` on two answers. -/
noncomputable def refA : PMF (Fin 2) :=
  PMF.ofFintype ![ENNReal.ofReal a, ENNReal.ofReal (1 - a)] (by
    have h1 : 0 ≤ 1 - a := by rw [one_sub_a]; positivity
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← ENNReal.ofReal_add a_pos.le h1, add_sub_cancel, ENNReal.ofReal_one])

theorem refA_toReal_zero : (refA 0).toReal = a := by
  simp [refA, ENNReal.toReal_ofReal a_pos.le]

theorem refA_toReal_one : (refA 1).toReal = 1 - a := by
  have h1 : 0 ≤ 1 - a := by rw [one_sub_a]; positivity
  simp [refA, ENNReal.toReal_ofReal h1]

/-- With the two reward values `0` and `1`, `β = 1`, the reference `(a, 1 - a)` and
`λ = e/(e - 1)`, the law `βq/(λ - r)` has total mass `1`, equals `((e - 2)/(e - 1), 1/(e - 1))`, and
equals the exponential tilt. -/
example :
    let r : Unit × Fin 2 → ℝ := fun p => ![0, 1] p.2
    let lam : ℝ := exp 1 / (exp 1 - 1)
    r ((), 0) ≠ r ((), 1) ∧ (∀ y, r ((), y) < lam) ∧
      ∑ y, 1 * (refA y).toReal / (lam - r ((), y)) = 1 ∧
      1 * (refA 0).toReal / (lam - r ((), 0)) = (exp 1 - 2) / (exp 1 - 1) ∧
      1 * (refA 1).toReal / (lam - r ((), 1)) = 1 / (exp 1 - 1) ∧
      ∀ y, 1 * (refA y).toReal / (lam - r ((), y)) =
        (KLRegularizedReward.optimalPolicy r (fun _ => refA) 1 () y).toReal := by
  intro r lam
  have he := two_lt_exp_one
  have hd : exp 1 - 1 ≠ 0 := by linarith
  have hl0 : lam - r ((), 0) = exp 1 / (exp 1 - 1) := by simp [r, lam]
  have hl1 : lam - r ((), 1) = 1 / (exp 1 - 1) := by
    simp only [r, lam, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring
  have h0 : 1 * (refA 0).toReal / (lam - r ((), 0)) = (exp 1 - 2) / (exp 1 - 1) := by
    rw [hl0, refA_toReal_zero]
    unfold a
    field_simp
  have h1 : 1 * (refA 1).toReal / (lam - r ((), 1)) = 1 / (exp 1 - 1) := by
    rw [hl1, refA_toReal_one, one_sub_a]
    field_simp
  have hZ : KLRegularizedReward.partitionFunction r (fun _ => refA) 1 () =
      exp 1 / (exp 1 - 1) := by
    rw [KLRegularizedReward.partitionFunction, Fin.sum_univ_two, refA_toReal_zero,
      refA_toReal_one, one_sub_a]
    simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_one,
      exp_zero]
    unfold a
    field_simp
    ring
  refine ⟨by simp [r], fun y => ?_, ?_, h0, h1, fun y => ?_⟩
  · fin_cases y
    · change (0 : ℝ) < exp 1 / (exp 1 - 1)
      exact div_pos (exp_pos 1) (by linarith)
    · change (1 : ℝ) < exp 1 / (exp 1 - 1)
      rw [one_lt_div (by linarith)]
      linarith
  · rw [Fin.sum_univ_two, h0, h1]
    field_simp
    ring
  · rw [KLRegularizedReward.optimalPolicy_toReal, hZ]
    fin_cases y
    · simp only [Fin.zero_eta] at h0 ⊢
      rw [h0]
      simp only [refA_toReal_zero, r, Matrix.cons_val_zero, div_one, exp_zero, mul_one]
      unfold a
      field_simp
    · simp only [Fin.mk_one] at h1 ⊢
      rw [h1]
      simp only [refA_toReal_one, one_sub_a, r, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        div_one]
      have : exp 1 ≠ 0 := (exp_pos 1).ne'
      field_simp

/-- The uniform law on three answers. -/
noncomputable def third : PMF (Fin 3) :=
  PMF.ofFintype (fun _ => 1 / 3) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ENNReal.div_eq_inv_mul, mul_one]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- With the three rewards `0, 1, 2`, the uniform reference on three answers and `β = 1`, the law
`βq/(λ - r)` differs from the exponential tilt for every `λ > 2` that gives it total mass `1`. -/
example (lam : ℝ) (hlam : ∀ y : Fin 3, ![0, 1, 2] y < lam)
    (hnorm : ∑ y : Fin 3, 1 * (third y).toReal / (lam - ![0, 1, 2] y) = 1) :
    ∃ y : Fin 3, 1 * (third y).toReal / (lam - ![0, 1, 2] y) ≠
      (KLRegularizedReward.optimalPolicy (fun p : Unit × Fin 3 => ![0, 1, 2] p.2) (fun _ => third)
        1 () y).toReal := by
  by_contra h
  push Not at h
  have hπ : ∀ y, third y ≠ 0 := fun y => by simp [third]
  have := (stationary_vs_tilt one_pos (fun p : Unit × Fin 3 => ![0, 1, 2] p.2) (fun _ => third) ()
    hπ hlam hnorm).2 h 0 1 2
  norm_num at this

/-- The uniform law on two answers. -/
noncomputable def half : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 1 / 2) (by rw [Fin.sum_univ_two, ENNReal.add_halves])

theorem half_toReal (y : Fin 2) : (half y).toReal = 1 / 2 := by
  simp [half]

/-- With a constant reward, the update vanishes at the logits `0`, where the softmax policy is the
uniform reference. -/
example (β c : ℝ) : ratioPenaltyUpdate β half (fun _ => c) 0 = 0 := by
  obtain ⟨hπ, hU, -⟩ := ratioPenaltyUpdate_eq β (q := half) (fun y => by simp [half])
    (fun _ => c) 0
  have hp : ∀ y, (softmaxPolicy (0 : EuclideanSpace ℝ (Fin 2)) y).toReal = 1 / 2 := fun y => by
    have h := hπ y
    simp only at h
    rw [h]
    simp [softmax]
  rw [hU]
  ext y
  simp only [hp, half_toReal, Fin.sum_univ_two, WithLp.ofLp_zero, Pi.zero_apply]
  ring

/-- With one answer, the update is `0` at every logit. -/
example (β : ℝ) (r : Unit → ℝ) (θ : EuclideanSpace ℝ Unit) :
    ratioPenaltyUpdate β (PMF.pure ()) r θ = 0 := by
  obtain ⟨hπ, hU, -⟩ := ratioPenaltyUpdate_eq β (q := PMF.pure ()) (fun y => by simp) r θ
  have hp : (softmaxPolicy θ ()).toReal = 1 := by
    have h := hπ ()
    simp only at h
    rw [h]
    simp [softmax]
  rw [hU]
  ext y
  simp [hp]

/-- With two answers, the uniform reference, `r = (1, 0)` and `β = 1`, the update vanishes at the
logits `log(βq(y)/(λ - r(y)))` with `λ = 1 + √2/2`. -/
example : ratioPenaltyUpdate 1 half ![1, 0]
    (WithLp.toLp 2 fun z => log (1 * (half z).toReal / (1 + √2 / 2 - ![1, 0] z))) = 0 := by
  obtain ⟨-, -, -, -, -, hlam, hnorm, -⟩ := two_answers
  have hq : ∀ y, half y ≠ 0 := fun y => by simp [half]
  obtain ⟨h1, -, h3⟩ := ratioPenaltyUpdate_eq_zero_iff one_pos hq ![1, 0]
  exact (h1 _).2 ⟨1 + √2 / 2, hlam, h3 _ hlam hnorm⟩

end CSLibExtTest.MachineLearning.VerifiableRewards.KLPenaltyStationary
