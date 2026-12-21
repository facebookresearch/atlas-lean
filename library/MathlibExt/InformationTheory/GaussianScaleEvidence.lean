/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real MeasureTheory ProbabilityTheory Finset
open scoped NNReal

/-- **Integrating out a Gaussian sample mean changes the best variance.**
Given $n>1$ real observations, let $m$ be their arithmetic mean and let
$S=\sum_i(x_i-m)^2>0$. Give the unknown location constant Lebesgue weight. At variance
$v>0$ the integrated Gaussian likelihood equals the likelihood at $m$ times
$\sqrt{2\pi v/n}$. The unique maximizing variance for this marginal likelihood is
$S/(n-1)$, rather than $S/n$. The normalization of the flat location weight is one.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).

Source: D. Bates, M. Mächler, B. Bolker and S. Walker, “Fitting Linear Mixed-Effects Models
using lme4,” arXiv:1406.5823v1 (23 June 2014), §3.4, (35)–(40),
<https://arxiv.org/html/1406.5823v1> Their integrated likelihood and maximizing variance give
the displayed formulas for one intercept, unit weights and independent errors. The statement
and proof here are this formalization's own. -/
public theorem gaussian_scale_evidence (n : ℕ) (hn : 1 < n) (x : Fin n → ℝ) :
    let m := (∑ i, x i) / (n : ℝ)
    let S := ∑ i, (x i - m) ^ 2
    let E := fun (v : ℝ≥0) => ∫ a : ℝ, ∏ i, gaussianPDFReal a v (x i)
    let best := Real.toNNReal (S / ((n : ℝ) - 1))
    0 < S → (∀ v : ℝ≥0, 0 < v → E v = (∏ i, gaussianPDFReal m v (x i)) * √(2 * π * v / n)) ∧
      0 < best ∧ ∀ v : ℝ≥0, 0 < v → E v ≤ E best ∧ (E v = E best ↔ v = best) := by
  intro m S E best hS
  have n1 : 1<(n:ℝ) := by exact_mod_cast hn
  have n0 : 0<(n:ℝ) := by linarith
  have xm : ∑ i,x i=(n:ℝ)*m := by dsimp only [m]; field_simp
  have center (a : ℝ) : (∑ i,(x i-a)^2)=S+n*(a-m)^2 := by
    have t i : (x i-a)^2=(x i-m)^2+2*(m-a)*x i+(a^2-m^2) := by ring
    simp_rw [t,sum_add_distrib,← mul_sum,xm]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp only [S]
    ring
  let peak := fun (v : ℝ≥0) => (√(2*π*(v:ℝ)))⁻¹^n*exp (-S/(2*v))
  have likelihood (v : ℝ≥0) (vp : 0<(v:ℝ)) a :
      (∏ i,gaussianPDFReal a v (x i))=peak v*exp (-(n/(2*v))*(a-m)^2) := by
    simp only [gaussianPDFReal_def,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
      ← exp_sum,← sum_div,sum_neg_distrib,center,peak,mul_assoc,← exp_add]
    congr 2; field_simp; ring
  have form (v : ℝ≥0) (vp : 0<v) : E v=peak v*√(2*π*v/n) := by
    dsimp only [E]; simp_rw [likelihood v vp,integral_const_mul]
    rw [show (∫ a : ℝ, exp (-(n/(2*(v:ℝ)))*(a-m)^2)) = ∫ t : ℝ, exp (-(n/(2*(v:ℝ)))*t^2) from
      integral_sub_right_eq_self (fun t : ℝ => exp (-(n/(2*(v:ℝ)))*t^2)) m,integral_gaussian]
    congr 2
    field_simp
  have b0 := div_pos hS (sub_pos.mpr n1)
  have bv : (best:ℝ)=S/(n-1) := Real.coe_toNNReal _ b0.le
  have bp : 0<best := Real.toNNReal_pos.mpr b0
  have lg (v : ℝ≥0) (vp : 0<v) :
      log (E v)= -((n:ℝ)-1)/2*log (v:ℝ)-S/(2*v) + (-(n:ℝ)/2*log (2*π)+log (2*π/n)/2) := by
    rw [form v vp]; dsimp only [peak]; have v0 : 0<(v:ℝ) := vp
    have a : 0<2*π*(v:ℝ) := by positivity
    rw [log_mul (mul_pos (pow_pos (inv_pos.mpr (sqrt_pos.mpr a)) _) (exp_pos _)).ne'
        (sqrt_pos.mpr (div_pos a n0)).ne',
      log_mul (pow_pos (inv_pos.mpr (sqrt_pos.mpr a)) _).ne' (exp_pos _).ne',log_pow,log_inv,
      log_sqrt a.le,log_exp,log_sqrt (div_pos a n0).le,
      log_div a.ne' n0.ne',log_mul (by positivity : 2*π≠0) v0.ne',
      log_div (by positivity : 2*π≠0) n0.ne']; ring
  refine ⟨fun v vp => by rw [form v vp,likelihood v vp m]; simp, bp,?_⟩
  intro v vp; have v0 : 0<(v:ℝ) := vp; have bf : 0<(best:ℝ) := bp
  have ev (u : ℝ≥0) (h : 0<u) : 0<E u := by rw [form u h]; dsimp [peak]; positivity
  have diff : log (E v)-log (E best)=((n:ℝ)-1)/2*(log ((best:ℝ)/v)-((best:ℝ)/v-1)) := by
    rw [lg v vp,lg best bp,log_div bf.ne' v0.ne',bv]; field_simp [sub_ne_zero.mpr n1.ne']; ring
  have ep := log_le_sub_one_of_pos (div_pos bf v0)
  refine ⟨(log_le_log_iff (ev v vp) (ev best bp)).mp (by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr n1.le) (sub_nonpos.mpr ep)]),?_⟩
  constructor
  · intro eq
    by_contra ne
    have h := log_lt_sub_one_of_pos (div_pos bf v0)
      (fun e => ne (NNReal.coe_injective ((div_eq_one_iff_eq v0.ne').mp e)).symm)
    rw [eq,sub_self] at diff; nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr n1) (sub_neg.mpr h)]
  · rintro rfl; rfl

end InformationTheory
