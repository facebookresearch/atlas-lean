/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.BooleanCube
public import MathlibExt.Probability.Hypercontractivity.SmallSetExpansion
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Real Finset StatMech.Probability
open scoped BigOperators

/-- **Exponential upper tail for low-degree scores on fair bits.**
Let a real score on the uniform bit cube have Fourier degree at most the positive
integer $k$. For $t\ge (\sqrt{2e})^k$, the probability that its absolute value reaches
$t$ times its quadratic norm is at most $\exp(-k t^{2/k}/(2e))$, provided the score
is not identically zero. With zero score the non-strict event instead has probability one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Theorem 9.23, p. 263. The book's proof normalizes the quadratic norm to one.
The bound above uses a nonzero score; the probability-one statement for the zero score and the
non-strict event is proved here. -/
theorem low_degree_score_tail {n k : ℕ} (hk : 0 < k) (f : BoolCube n → ℝ)
    (deg : MultilinearDegreeLE n f k) (t : ℝ) (large : sqrt (2 * exp 1) ^ k ≤ t) :
    let m := bnt_qnorm 2 f
    let P := 𝔼 x, if t * m ≤ |f x| then (1 : ℝ) else 0
    (f ≠ (fun _ => 0) → P ≤ exp (-(k : ℝ) * t ^ (2 / (k : ℝ)) / (2 * exp 1))) ∧
      (f = (fun _ => 0) → P = 1) := by
  classical
  intro m P
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have tp : 0<t := (pow_pos (sqrt_pos.mpr (by positivity)) k).trans_le large
  let q := t^(2/(k:ℝ))/exp 1
  have minq : 2 ≤ q := by
    apply (le_div_iff₀ (exp_pos _)).mpr
    have e : (sqrt (2*exp 1)^k)^(2/(k:ℝ))=2*exp 1 := by
      rw [← rpow_natCast_mul (sqrt_nonneg _),show (k:ℝ)*(2/(k:ℝ))=2 by field_simp]
      rw [rpow_two,sq_sqrt (by positivity)]
    rw [← e]; apply rpow_le_rpow (by positivity) large (by positivity)
  have qp : 0<q := by linarith
  have sqnorm (g : BoolCube n → ℝ) : bnt_qnorm 2 g^2=∑ S,boolFourierCoeff n g S ^2 :=
    (bnt_qnorm_two_sq g).trans (expect_sq_eq_sum_boolFourierCoeff_sq g)
  constructor
  · intro nz
    have mp : 0<m := by
      by_contra! hyp; have z := le_antisymm hyp (bnt_qnorm_nonneg _ f)
      have em : (𝔼 x,f x^2)=0 := by rw [← bnt_qnorm_two_sq]; change m^2=0; simp [z]
      apply nz; funext x
      have v := (expect_eq_zero_iff_of_nonneg (s := univ)
        (fun y _ => sq_nonneg (f y))).mp em x (mem_univ _)
      simpa using v
    let r := sqrt q; have rp : 0<r := sqrt_pos.mpr qp
    have R : 1≤r := one_le_sqrt.mpr (by linarith)
    have H := hypercontractivity_theorem (boolNoiseOp r f) (p := 2) (q := q) (ρ := r⁻¹)
      (by norm_num) minq (inv_nonneg.mpr rp.le) (by
        dsimp only [r]; rw [← sqrt_inv,show (2:ℝ)-1=1 by norm_num, ← one_div]
        exact sqrt_le_sqrt (one_div_le_one_div_of_le (by linarith) (by linarith)))
    rw [boolNoiseOp_boolNoiseOp,inv_mul_cancel₀ rp.ne',boolNoiseOp_one] at H
    have grow : bnt_qnorm 2 (boolNoiseOp r f)≤r^k*m := by
      apply (sq_le_sq₀ (bnt_qnorm_nonneg _ _) (by positivity)).mp
      rw [mul_pow,sqnorm,sqnorm, mul_sum]; apply sum_le_sum; intro S _
      rw [boolFourierCoeff_boolNoiseOp,mul_pow]; by_cases low : S.card≤k
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg rp.le _)
          (pow_le_pow_right₀ R low) _) (sq_nonneg _)
      · simp [deg S (lt_of_not_ge low)]
    have up : P*(t*m)^q ≤ bnt_qnorm q f^q := by
      rw [bnt_qnorm_rpow_self qp.ne']; dsimp only [P,bnt_qnormPow]
      rw [bnt_uexp_eq_expect,expect_mul]
      apply expect_le_expect; intro x _; split_ifs with hx
      · rw [one_mul]; exact rpow_le_rpow (mul_nonneg tp.le mp.le) hx qp.le
      · rw [zero_mul]; positivity
    have M := up.trans (rpow_le_rpow (bnt_qnorm_nonneg _ _) (H.trans grow) qp.le)
    have W : P ≤ (r^k/t)^q := by
      apply (le_div_iff₀ (rpow_pos_of_pos (mul_pos tp mp) q)).2 at M
      convert M using 1
      rw [div_rpow (pow_nonneg rp.le _) tp.le,mul_rpow (pow_nonneg rp.le _) mp.le,
        mul_rpow tp.le mp.le]
      field_simp
    have rt : r^k/t = exp (-(k:ℝ)/2) := by
      dsimp only [r,q]
      rw [sqrt_eq_rpow, ← rpow_mul_natCast (by positivity),div_rpow (by positivity) (exp_pos _).le,
        ← rpow_mul tp.le, ← exp_mul]; rw [show 2/(k:ℝ)*((1/2)*(k:ℝ))=1 by field_simp,rpow_one]
      rw [neg_div,exp_neg,show 1*(1/2*(k:ℝ))=(k:ℝ)/2 by ring]; field_simp
    rw [rt, ← exp_mul] at W; convert W using 2; dsimp only [q]; ring
  · rintro rfl; dsimp only [P,m]; simp [bnt_qnorm,bnt_qnormPow,bnt_uexp_eq_expect]

end BooleanCube
