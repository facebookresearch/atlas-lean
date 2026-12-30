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
open Finset Real StatMech.Probability
open scoped BigOperators

/-- **A bounded Walsh multiplier of degree at most $k$ costs at most $(\sqrt{q-1})^k$ in $L^q$.**
Let $n,k$ be natural numbers, let $q\ge2$ be real, and let $f$ be a real-valued function on the
Boolean cube of $n$ independent uniform signs. Use the uniform averages
$\|g\|_r=(2^{-n}\sum_x |g(x)|^r)^{1/r}$ throughout, and let $\hat f(S)$ be the Walsh–Fourier
coefficients of $f$ (averages of $f\chi_S$). For real weights $w_S$ with $|w_S|\le1$ whenever
$|S|\le k$, put $P_w f=\sum_{|S|\le k} w_S\hat f(S)\chi_S$. Then
$\|P_w f\|_q\le(\sqrt{q-1})^k\|f\|_2$; in particular this holds for the degree-$\le k$
projection, where every $w_S=1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.8(a), p. 271, asks for a degree-cutoff projection bound and
suggests bounding its q-norm by (√(q−1))^k times the input 2-norm for q≥2. That stronger
projection estimate and its extension to any real multipliers of magnitude at most one supported
in those degrees are proved here. -/
theorem upper_moment_degree_multiplier {n : ℕ} (f : BoolCube n → ℝ) (k : ℕ) (q : ℝ) (hq : 2 ≤ q) :
    let P := fun (w : Finset (Fin n) → ℝ) (x : BoolCube n) =>
      ∑ S : Finset (Fin n) with S.card≤k,w S*boolFourierCoeff n f S*cubeChi n S x
    (∀ w : Finset (Fin n) → ℝ,(∀ S,S.card≤k → |w S|≤1) →
      bnt_qnorm q (P w) ≤ (sqrt (q-1))^k*bnt_qnorm 2 f) ∧
      bnt_qnorm q (P (fun _ => 1)) ≤ (sqrt (q-1))^k*bnt_qnorm 2 f := by
  classical
  intro P
  let a := sqrt (q-1)
  have a1 : 1 ≤ a := by simpa [a] using sqrt_le_sqrt (show (1:ℝ) ≤ q-1 by linarith)
  have ap : 0<a := lt_of_lt_of_le zero_lt_one a1
  have bound (w : Finset (Fin n) → ℝ) (hw : ∀ S,S.card≤k → |w S|≤1) :
      bnt_qnorm q (P w) ≤ a^k*bnt_qnorm 2 f := by
    let d := fun S : Finset (Fin n) => if S.card≤k then a^S.card*w S*boolFourierCoeff n f S else 0
    let g := fun x => ∑ S,d S*cubeChi n S x
    have cf S : boolFourierCoeff n g S=d S := boolFourierCoeff_sum_mul_cubeChi ..
    have L S : d S^2 ≤ (a^k)^2*boolFourierCoeff n f S^2 := by
      dsimp only [d]; split_ifs with le
      · rw [mul_pow,mul_pow]; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have e := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hw S le); rw [sq_abs,one_pow] at e
        exact (mul_le_of_le_one_right (sq_nonneg _) e).trans
          (pow_le_pow_left₀ (pow_nonneg ap.le _) (pow_le_pow_right₀ a1 le) _)
      · rw [zero_pow (by decide : 2≠0)]; positivity
    have energy : bnt_qnorm 2 g ≤ a^k*bnt_qnorm 2 f := by
      apply (sq_le_sq₀ (bnt_qnorm_nonneg ..)
        (mul_nonneg (pow_nonneg ap.le _) (bnt_qnorm_nonneg ..))).mp
      rw [mul_pow,bnt_qnorm_two_sq,bnt_qnorm_two_sq]
      simp_rw [expect_sq_eq_sum_boolFourierCoeff_sq,cf,mul_sum]
      exact sum_le_sum fun S _ => L S
    have same : boolNoiseOp a⁻¹ g=P w := by
      funext x; rw [boolNoiseOp_eq_sum]; dsimp only [P]; rw [sum_filter]
      apply sum_congr rfl; intro S _
      rw [cf]; dsimp only [d]; split_ifs with h
      · rw [inv_pow]; field_simp [ap.ne']
      · ring
    have rate : a⁻¹ ≤ sqrt (((2:ℝ)-1)/(q-1)) := by norm_num [a,one_div,sqrt_inv]
    have H := hypercontractivity_theorem g (by norm_num : (1:ℝ)≤2) hq (inv_nonneg.mpr ap.le) rate
    rw [same] at H; exact H.trans energy
  exact ⟨bound,bound (fun _ => 1) (fun _ _ => by norm_num)⟩

end BooleanCube
