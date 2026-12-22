/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HeightOneMultipleZetaSeries
public import MathlibExt.NumberTheory.HyperharmonicEulerSums
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The hyperharmonic zeta series

For complex orders with `0 < s.re`, `‖r‖ < ‖s‖` and `r.re < s.re`, the depth expansion
of the hyperharmonic zeta function has coefficients `(j + 1) * heightOneMultipleZeta (s + 1) j`.

## References

* [P. T. Young, *Series of Height One Multiple Zeta Functions* (Theorem 3)][young2024heightone]
-/

namespace MetaMathlibExt

open Finset Polynomial Filter Complex
open scoped Topology

private noncomputable def row (n : ℕ) : ℂ[X] :=
  X * ∏ i ∈ Icc 1 n, (1 + C (1 / (i : ℂ)) * X)

private abbrev d (n : ℕ) : ℂ := (n : ℂ) + 1

private lemma d_ne (n : ℕ) : d n ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n

private lemma row_succ (n : ℕ) : row (n + 1) = row n * (1 + C (1 / d n) * X) := by
  simp only [row, prod_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.cast_succ, mul_assoc, d]

private lemma row_coeff (n j : ℕ) : (row n).coeff (j + 1) =
    ∑ T ∈ (Icc 1 n).powersetCard j, ∏ m ∈ T, (1 / (m : ℂ)) := by
  classical
  rw [row, coeff_X_mul]
  simp_rw [add_comm (1 : ℂ[X])]
  rw [prod_add]
  simp only [prod_const_one, mul_one, finsetSum_coeff, prod_mul_distrib, prod_const,
    ← map_prod, coeff_C_mul, coeff_X_pow]
  simp only [mul_ite, mul_one, mul_zero, eq_comm (a := j), ← sum_filter]
  congr 1
  ext T
  simp [mem_powersetCard]

private lemma row_values (n : ℕ) (z : ℂ) :
    (row n).eval z = d n * generalizedHyperharmonic (n + 1) 0 z ∧
    (row n).derivative.eval z = d n * generalizedHyperharmonic (n + 1) 1 z := by
  induction n with
  | zero => simp [row, d, generalizedHyperharmonic_one_zero, generalizedHyperharmonic_one_one]
  | succ n ih =>
    have h₀ := generalizedHyperharmonic_succ z (n + 1) 0
    have h₁ := generalizedHyperharmonic_succ z (n + 1) 1
    simp only [↓reduceIte, add_zero, one_ne_zero, Nat.sub_self, Nat.cast_succ] at h₀ h₁
    simp only [row_succ, derivative_mul, derivative_add, derivative_one, derivative_C,
      derivative_X, zero_mul, zero_add, mul_one, eval_mul, eval_add, eval_C, eval_X, eval_one,
      ih.1, ih.2]
    dsimp only [d]
    rw [Nat.cast_succ, h₀, h₁]
    have hn := d_ne n
    dsimp only [d] at hn
    constructor <;> field_simp <;> ring

private lemma factor_bound {z : ℂ} {b M t : ℝ} (hz : z.re ≤ b) (hM : ‖z‖ ≤ M)
    (ht : 1 ≤ t) : ‖1 + z / (t : ℂ)‖ ≤
      Real.exp (b / t + M ^ 2 * (1 / t - 1 / (t + 1))) := by
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hn : 0 ≤ M := (norm_nonneg _).trans hM
  have hs : ‖1 + z / (t : ℂ)‖ ^ 2 = 1 + 2 * z.re / t + ‖z‖ ^ 2 / t ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
      Complex.add_im, Complex.one_im, zero_add, Complex.div_ofReal_re, Complex.div_ofReal_im]
    ring
  have ht'' : 1 / t ^ 2 ≤ 2 * (1 / t - 1 / (t + 1)) := by
    field_simp
    nlinarith
  have h₁ := mul_le_mul_of_nonneg_left ht'' (sq_nonneg M)
  have h₂ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hM 2) (sq_nonneg t)
  have h₃ := div_le_div_of_nonneg_right hz ht'.le
  have h := Real.add_one_le_exp (2 * (b / t + M ^ 2 * (1 / t - 1 / (t + 1))))
  rw [two_mul, Real.exp_add] at h
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [hs, sq (Real.exp _)]
  apply le_trans _ h
  calc
    _ ≤ 1 + 2 * (b / t) + M ^ 2 * (2 * (1 / t - 1 / (t + 1))) := by
      rw [mul_div_assoc]
      gcongr
      exact h₂.trans (by simpa [div_eq_mul_inv] using h₁)
    _ = _ := by ring

private abbrev t (n : ℕ) : ℝ := (n : ℝ) + 1

private lemma d_cast (n : ℕ) : (t n : ℂ) = d n := by simp [t, d]

private lemma row_bound {z : ℂ} {b M : ℝ} (hz : z.re ≤ b) (hb : 0 ≤ b) (hM : ‖z‖ ≤ M)
    (n : ℕ) : ‖(row n).eval z‖ ≤ M * Real.exp (b + M ^ 2) * t n ^ b := by
  have hM0 := (norm_nonneg z).trans hM
  have h (k : ℕ) : ‖(row k).eval z‖ ≤ M *
      Real.exp (b * (harmonic k : ℝ) + M ^ 2 * (1 - 1 / t k)) := by
    induction k with
    | zero => simpa [row, t] using hM
    | succ k ih =>
      have hstep := factor_bound hz hM (show 1 ≤ t k by simp [t])
      rw [d_cast] at hstep
      rw [row_succ, eval_mul, eval_add, eval_one, eval_mul, eval_C, eval_X,
        one_div_mul_eq_div, norm_mul]
      refine (mul_le_mul ih hstep (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add, harmonic_succ]
      push_cast
      simp only [t, Nat.cast_succ]
      congr 2
      ring
  have hH : (harmonic n : ℝ) ≤ 1 + Real.log (t n) := by
    by_cases hn : n = 0
    · simp [hn, t]
    · exact (harmonic_le_one_add_log n).trans (add_le_add_right (Real.log_le_log
        (by exact_mod_cast Nat.pos_of_ne_zero hn) (by dsimp [t]; linarith)) 1)
  refine (h n).trans ?_
  rw [mul_assoc, Real.rpow_def_of_pos (by dsimp [t]; positivity), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM0
  have hminus : M ^ 2 * (1 - 1 / t n) ≤ M ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (by dsimp [t]; positivity))
  nlinarith [mul_le_mul_of_nonneg_left hH hb]

private noncomputable abbrev x (n : ℕ) : ℂ := 1 / d n

private noncomputable def term (p : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (row n).eval z * d n ^ (-p)

private lemma term_add_one (p : ℂ) (n : ℕ) (z : ℂ) :
    term (p + 1) n z = term p n z * x n := by
  simp only [term, neg_add, Complex.cpow_add _ _ (d_ne n), Complex.cpow_neg_one, x, one_div,
    mul_assoc]

private lemma term_bound {z p : ℂ} {b M : ℝ} (hz : z.re ≤ b) (hb : 0 ≤ b) (hM : ‖z‖ ≤ M)
    (n : ℕ) : ‖term p n z‖ ≤ M * Real.exp (b + M ^ 2) * t n ^ (b - p.re) := by
  have ht : 0 < t n := by dsimp [t]; positivity
  rw [term, norm_mul, ← d_cast, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.neg_re,
    sub_eq_add_neg, Real.rpow_add ht, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (row_bound hz hb hM n) (Real.rpow_nonneg ht.le _)

private lemma term_majorant {p : ℂ} {b M : ℝ} (hb : 0 ≤ b) (hp : b < p.re)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) : ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n z, z.re ≤ b → ‖z‖ ≤ M → ‖term (p + 1) n z * g (x n)‖ ≤ u n := by
  have hx : Tendsto x atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨B, hB⟩ := (hg.continuousAt.tendsto.comp hx).norm.bddAbove_range
  let e := b - (p + 1).re
  have hs : Summable (fun n => t n ^ e) := by
    have he : e < -1 := by change b - (p.re + 1) < -1; linarith
    simpa only [t, Nat.cast_succ] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr he)
  refine ⟨_, (hs.mul_left (M * Real.exp (b + M ^ 2))).mul_right B, fun n z hz hM => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (term_bound hz hb hM n) (hB ⟨n, rfl⟩) (norm_nonneg _)
    (by have := (norm_nonneg _).trans hM; positivity)

private lemma term_lim {p z : ℂ} (hp : 0 < p.re) (hz : z.re < p.re) :
    Tendsto (fun n => term p n z) atTop (𝓝 0) := by
  let b := max z.re 0
  have hb : b < p.re := max_lt hz hp
  have ht : Tendsto t atTop atTop := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (tendsto_add_atTop_nat 1) |>.congr (fun n => by simp [t])
  have he := (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp ht
  apply squeeze_zero_norm (fun n => term_bound (le_max_left ..) (le_max_right ..) le_rfl n)
  simpa only [Function.comp_apply, neg_sub, mul_zero] using
    he.const_mul (‖z‖ * Real.exp (b + ‖z‖ ^ 2))

private noncomputable def amp (p w : ℂ) := (1 + w) ^ (-p)

private lemma amp_analytic (p : ℂ) : AnalyticAt ℂ (amp p) 0 := by
  unfold amp
  exact (analyticAt_const.add analyticAt_id).cpow analyticAt_const (by simp)

private lemma amp_slope_zero (p : ℂ) : dslope (amp p) 0 0 = -p := by
  rw [dslope_same]
  change deriv (fun w : ℂ => (1 + w) ^ (-p)) 0 = -p
  simpa using (((hasDerivAt_id (0 : ℂ)).const_add 1).cpow_const (c := -p)
    (by simp)).deriv

private lemma split_slope (g : ℂ → ℂ) (n : ℕ) : g (x n) = g 0 + x n * dslope g 0 (x n) := by
  simpa only [sub_zero, smul_eq_mul] using
    (eq_sub_iff_add_eq'.mp (sub_smul_dslope g 0 (x n))).symm

private lemma term_succ (p : ℂ) (n : ℕ) (z : ℂ) :
    term p (n + 1) z = term p n z * (1 + x n * z) * amp p (x n) := by
  have ht : 0 < t n := by dsimp [t]; positivity
  have hr : t (n + 1) = t n * (1 + 1 / t n) := by
    dsimp only [t]
    push_cast
    field_simp
  have hc : d (n + 1) ^ (-p) = d n ^ (-p) * amp p (x n) := by
    rw [← d_cast, hr, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ht.le (by positivity)]
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, t,
      Complex.ofReal_natCast, d, amp, x]
  rw [term, row_succ, eval_mul, eval_add, eval_one, eval_mul, eval_C, eval_X, hc, term]
  ring

-- The analytic part of the first difference starts with `(z - p) * x n`.
-- Removing that term leaves a factor `(x n)²`, hence a faster-decaying Dirichlet series.
private lemma term_difference (p z : ℂ) (n : ℕ) :
    let D := dslope (amp p) 0
    let E := dslope D 0
    term p (n + 1) z - term p n z = (z - p) * term (p + 1) n z +
      term (p + 1 + 1) n z * E (x n) + z * (term (p + 1 + 1) n z * D (x n)) := by
  dsimp only
  rw [term_succ, term_add_one (p + 1), term_add_one p]
  have ha := split_slope (amp p) n
  have hd := split_slope (dslope (amp p) 0) n
  rw [amp_slope_zero] at hd
  rw [show amp p 0 = 1 by simp [amp]] at ha
  linear_combination (term p n z * (1 + x n * z)) * ha + (term p n z * x n) * hd

-- An analytic extension is needed on the disk, but the original Dirichlet sum is
-- evaluated only on its half-plane of convergence.
private def ExtendsOn (R : ℝ) (p : ℂ) := ∀ g : ℂ → ℂ, AnalyticAt ℂ g 0 →
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 R) ∧
    ∀ z ∈ Metric.ball 0 R, z.re < p.re → HasSum (fun n => term (p + 1) n z * g (x n)) (F z)

private lemma extends_of_re {R : ℝ} {p : ℂ} (hR : 0 ≤ R) (hp : R < p.re) : ExtendsOn R p := by
  intro g hg
  obtain ⟨u, hu, h⟩ := term_majorant (M := R) hR hp hg
  have hbound (i : ℕ) (z : ℂ) (hz : z ∈ Metric.ball 0 R) :=
    h i z ((re_le_norm z).trans (mem_ball_zero_iff.mp hz).le) (mem_ball_zero_iff.mp hz).le
  refine ⟨_, Complex.differentiableOn_tsum_of_summable_norm hu (fun n => ?_) Metric.isOpen_ball
    hbound, fun z hz _ => (hu.of_norm_bounded (fun n => hbound n z hz)).hasSum⟩
  exact ((row n).differentiable.mul_const _).differentiableOn.mul_const _

private lemma summable_term {p z : ℂ} (hp : 0 < p.re) (hz : z.re < p.re) :
    Summable (fun n => term (p + 1) n z) := by
  obtain ⟨u, hu, h⟩ := term_majorant (M := ‖z‖) (le_max_right z.re 0) (max_lt hz hp)
    (g := fun _ => 1) analyticAt_const
  exact hu.of_norm_bounded fun n => by simpa using h n z (le_max_left ..) le_rfl

private lemma sum_accelerated {p z A B : ℂ} (hp : 0 < p.re) (hz : z.re < p.re) (hne : z ≠ p)
    (hA : HasSum (fun n => term (p + 1 + 1) n z * dslope (dslope (amp p) 0) 0 (x n)) A)
    (hB : HasSum (fun n => term (p + 1 + 1) n z * dslope (amp p) 0 (x n)) B) :
    HasSum (fun n => term (p + 1) n z) ((-z - A - z * B) / (z - p)) := by
  have h := (summable_term hp hz).hasSum
  have hΔ := ((h.mul_left (z - p)).add hA).add (hB.mul_left z)
  have hlim := (hΔ.congr_fun (term_difference p z)).tendsto_sum_nat
  simp only [sum_range_sub (fun n => term p n z)] at hlim
  have he := tendsto_nhds_unique hlim ((term_lim hp hz).sub_const (term p 0 z))
  rw [show term p 0 z = z by simp [term, row, d], zero_sub] at he
  convert h using 1
  symm
  apply (eq_div_iff (sub_ne_zero.mpr hne)).mpr
  linear_combination he

private lemma extends_step {p : ℂ} {R : ℝ} (hp : 0 < p.re) (hR : R ≤ ‖p‖)
    (hnext : ExtendsOn R (p + 1)) : ExtendsOn R p := by
  intro g hg
  obtain ⟨A, hA, hsumA⟩ := hnext _ (((amp_analytic p).dslope 0).dslope 0)
  obtain ⟨B, hB, hsumB⟩ := hnext _ ((amp_analytic p).dslope 0)
  obtain ⟨G, hG, hsumG⟩ := hnext _ (hg.dslope 0)
  have hne {z : ℂ} (hz : z ∈ Metric.ball 0 R) : z ≠ p :=
    fun he => (mem_ball_zero_iff.mp hz).not_ge (he ▸ hR)
  let F (z : ℂ) := (-z - A z - z * B z) / (z - p)
  have hF : DifferentiableOn ℂ F (Metric.ball 0 R) :=
    (((differentiableOn_id.neg.sub hA).sub (differentiableOn_id.mul hB)).div
      (differentiableOn_id.sub_const p) fun _ hz => sub_ne_zero.mpr (hne hz))
  refine ⟨fun z => F z * g 0 + G z, (hF.mul_const _).add hG, fun z hz hzp => ?_⟩
  have hz' : z.re < (p + 1).re := by change z.re < p.re + 1; linarith
  have h := sum_accelerated hp hzp (hne hz) (hsumA z hz hz') (hsumB z hz hz')
  refine ((h.mul_right (g 0)).add (hsumG z hz hz')).congr_fun fun n => ?_
  rw [split_slope g n, term_add_one (p + 1)]
  ring

private lemma extension {p : ℂ} {R : ℝ} (hp : 0 < p.re) (hR : 0 ≤ R) (hRp : R ≤ ‖p‖) :
    ExtendsOn R p := by
  obtain ⟨k, hk⟩ := exists_nat_gt (R - p.re)
  have H (m : ℕ) : ∀ w : ℂ, 0 < w.re → R ≤ ‖w‖ → R < w.re + m → ExtendsOn R w := by
    induction m with
    | zero => intro w _ _ hw; exact extends_of_re hR (by simpa using hw)
    | succ m ih =>
      intro w hw hRw hm
      apply extends_step hw hRw
      apply ih
      · change 0 < w.re + 1; linarith
      · refine hRw.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
        simp only [Complex.sq_norm, Complex.normSq_apply, add_re, one_re, add_im, one_im, add_zero]
        nlinarith
      · simp only [Nat.cast_succ] at hm
        change R < w.re + 1 + m
        linarith
  exact H k p hp hRp (by linarith)

private lemma hasSum_poly_derivatives {q : ℕ → ℂ[X]} {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (h : TendstoLocallyUniformlyOn
      (fun (S : Finset ℕ) z => (∑ n ∈ S, q n).eval z) F atTop U) {z : ℂ} (hz : z ∈ U)
    (k : ℕ) : HasSum (fun n => (derivative^[k] (q n)).eval z) (iteratedDeriv k F z) := by
  have H (j : ℕ) : TendstoLocallyUniformlyOn
      (fun (S : Finset ℕ) z => (derivative^[j] (∑ n ∈ S, q n)).eval z)
      (iteratedDeriv j F) atTop U := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      have hj := ih.deriv (.of_forall fun _ => Polynomial.differentiableOn _) hU
      have hd (q : ℂ[X]) : deriv (fun z => q.eval z) = fun z => q.derivative.eval z :=
        funext fun _ => q.deriv
      simpa only [Function.comp_def, hd, Function.iterate_succ_apply', iteratedDeriv_succ] using hj
  simpa only [HasSum, SummationFilter.unconditional_filter, iterate_derivative_sum, eval_finsetSum]
    using (H k).tendsto_at hz

private noncomputable def weightedRow (s : ℂ) (n : ℕ) : ℂ[X] :=
  C (d n ^ (-(s + 1))) * row n

private lemma weightedRow_eval (s : ℂ) (n : ℕ) (z : ℂ) :
    (weightedRow s n).eval z = term (s + 1) n z := by simp [weightedRow, term, mul_comm]

private lemma weightedRow_deriv (s : ℂ) (n : ℕ) (z : ℂ) :
    (weightedRow s n).derivative.eval z = generalizedHyperharmonic (n + 1) 1 z * d n ^ (-s) := by
  rw [weightedRow, derivative_C_mul, eval_mul, eval_C, (row_values n z).2, neg_add,
    Complex.cpow_add _ _ (d_ne n), Complex.cpow_neg_one]
  field_simp [d_ne]

private lemma weightedRow_coeff (s : ℂ) (j n : ℕ) :
    (derivative^[j + 1] (weightedRow s n)).eval 0 =
      ((j + 1).factorial : ℂ) * (d n ^ (-(s + 1)) *
        ∑ T ∈ (Icc 1 n).powersetCard j, ∏ m ∈ T, (1 / (m : ℂ))) := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul, weightedRow, coeff_C_mul, row_coeff]

private lemma polynomial_limit {s : ℂ} {b R : ℝ} (hb : 0 ≤ b) (hbs : b < s.re) {F : ℂ → ℂ}
    (hF : ∀ z ∈ Metric.ball 0 R, z.re < s.re → HasSum (fun n => term (s + 1) n z) (F z)) :
    TendstoLocallyUniformlyOn (fun (S : Finset ℕ) z => (∑ n ∈ S, weightedRow s n).eval z)
      F atTop (Metric.ball 0 R ∩ {z : ℂ | z.re < b}) := by
  let U := Metric.ball (0 : ℂ) R ∩ {z : ℂ | z.re < b}
  obtain ⟨u, hu, h⟩ := term_majorant (M := R) hb hbs (g := fun _ => 1) analyticAt_const
  have hU (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖term (s + 1) n z‖ ≤ u n := by
    simpa using h n z hz.2.le (mem_ball_zero_iff.mp hz.1).le
  have hlim := (tendstoUniformlyOn_tsum hu hU).congr_right
    (fun z hz => (hF z hz.1 (hz.2.trans hbs)).tsum_eq)
  simpa only [eval_finsetSum, weightedRow_eval] using hlim.tendstoLocallyUniformlyOn

/-- **Expansion of the hyperharmonic zeta function in height one multiple zeta values.** Let $r$
and $s$ be complex numbers with $\operatorname{Re} s > 0$, $|r| < |s|$ and
$\operatorname{Re} r < \operatorname{Re} s$. Write $\zeta(s, \{1\}^j)$ for the height one multiple
zeta function, $H_m^{[r]}(k)$ for the generalized hyperharmonic numbers and
$H_m^{[r]} = H_m^{[r]}(1)$; equivalently, $H_m^{[r]}$ is the derivative of $\binom{m + r - 1}{m}$
with respect to $r$. Then the series $\sum_{j \ge 0} (j + 1) \, \zeta(s + 1, \{1\}^j) \, r^j$ is
summable with sum the hyperharmonic zeta function $\sigma(r, s) = \sum_{m \ge 1} H_m^{[r]} m^{-s}$.

Source: Paul Thomas Young, *Series of Height One Multiple Zeta Functions*, INTEGERS 24
(2024), Article A43, Theorem 3, second equality (`integers-2024-A43-thm-3`). -/
public theorem hasSum_succ_mul_heightOneMultipleZeta_mul_pow {r s : ℂ} (hs : 0 < s.re)
    (hr : ‖r‖ < ‖s‖) (hrs : r.re < s.re) :
    HasSum (fun j : ℕ => ((j : ℂ) + 1) * heightOneMultipleZeta (s + 1) j * r ^ j)
      (∑' m : ℕ, generalizedHyperharmonic (m + 1) 1 r * ((m : ℂ) + 1) ^ (-s)) := by
  obtain ⟨F, hF, he⟩ := extension hs (norm_nonneg s) le_rfl (fun _ => 1) analyticAt_const
  obtain ⟨b, hb, hbs⟩ := exists_between (max_lt hrs hs)
  let U := Metric.ball (0 : ℂ) ‖s‖ ∩ {z : ℂ | z.re < b}
  have hb0 : 0 < b := (le_max_right ..).trans_lt hb
  have hU : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_re continuous_const)
  have hrU : r ∈ U := ⟨mem_ball_zero_iff.mpr hr, (le_max_left ..).trans_lt hb⟩
  have h0U : 0 ∈ U := ⟨Metric.mem_ball_self ((norm_nonneg r).trans_lt hr), hb0⟩
  have hlim := polynomial_limit hb0.le hbs (fun z hz hz' => by simpa using he z hz hz')
  have hval := (hasSum_poly_derivatives hU hlim hrU 1).tsum_eq
  simp only [Function.iterate_one, weightedRow_deriv, iteratedDeriv_one] at hval
  have hcoeff (j : ℕ) : iteratedDeriv j (deriv F) 0 =
      ((j + 1).factorial : ℂ) * heightOneMultipleZeta (s + 1) j := by
    rw [← iteratedDeriv_succ', ← (hasSum_poly_derivatives hU hlim h0U (j + 1)).tsum_eq]
    simp only [weightedRow_coeff, tsum_mul_left, heightOneMultipleZeta, d]
  rw [hval]
  refine (hasSum_taylorSeries_on_ball (hF.deriv Metric.isOpen_ball) hrU.1).congr_fun fun j => ?_
  rw [sub_zero, hcoeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  simp only [smul_eq_mul]
  field_simp [show (j.factorial : ℂ) ≠ 0 by exact_mod_cast j.factorial_ne_zero]

end MetaMathlibExt
