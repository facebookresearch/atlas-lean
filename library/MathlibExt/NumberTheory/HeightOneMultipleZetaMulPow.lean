/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HeightOneMultipleZetaSeries
import MathlibExt.NumberTheory.HeightOneMultipleZetaHyperharmonicSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Expansion of the multiple Hurwitz zeta function in the order

In the coordinate `z = r - 1`, the hyperharmonic expansion bounds the radius of the
height-one series from below. The finite product for each Dirichlet coefficient identifies
the two sums near zero. Both are holomorphic on the intersection of the disk with the
half-plane of convergence, so the identity holds throughout that intersection.
-/

namespace MetaMathlibExt

open Finset Complex
open scoped Topology

private lemma depth_majorant {s : ℂ} (hs : 1 < s.re) {R : ℝ} (hR : 0 ≤ R)
    (hRs : R < ‖s - 1‖) : Summable (fun j : ℕ => ‖heightOneMultipleZeta s j‖ * R ^ j) := by
  have hpos : 0 < (s - 1).re := by simpa using sub_pos.mpr hs
  have h := hasSum_succ_mul_heightOneMultipleZeta_mul_pow (s := s - 1) (r := -(R : ℂ))
    hpos (by simpa [abs_of_nonneg hR] using hRs) (by simp; linarith)
  have hn := h.summable.norm
  simp only [sub_add_cancel, norm_mul, norm_pow, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hR, ← Nat.cast_succ, Complex.norm_natCast] at hn
  apply hn.of_nonneg_of_le (fun _ => by positivity)
  intro j
  gcongr
  exact le_mul_of_one_le_left (norm_nonneg _) (by simp)

private noncomputable def orderCoeff (n : ℕ) (z : ℂ) : ℂ :=
  ∏ i ∈ Icc 1 n, (1 + z / (i : ℂ))

private lemma orderCoeff_eq (n : ℕ) (z : ℂ) :
    orderCoeff n z = (ascPochhammer ℂ n).eval (z + 1) / n.factorial := by
  induction n with
  | zero => simp [orderCoeff]
  | succ n ih =>
    rw [orderCoeff, prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    change orderCoeff n z * _ = _
    rw [ih, ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
    ring

private lemma orderCoeff_analytic (n : ℕ) : Differentiable ℂ (orderCoeff n) := by
  unfold orderCoeff
  fun_prop

-- Bound the squared norm of the product before summing. The linear terms contribute
-- the harmonic sum, and the quadratic terms have a bound independent of `n`.
private lemma orderCoeff_bound {b M : ℝ} (hb : 0 ≤ b) {z : ℂ} (hz : z.re ≤ b)
    (hM : ‖z‖ ≤ M) (n : ℕ) :
    ‖orderCoeff n z‖ ≤ Real.exp (b + M ^ 2 * ∑' i : ℕ, 1 / (i : ℝ) ^ 2) *
      ((n : ℝ) + 1) ^ b := by
  let Q := ∑' i : ℕ, 1 / (i : ℝ) ^ 2
  have hH : (harmonic n : ℝ) ≤ 1 + Real.log ((n : ℝ) + 1) := by
    by_cases hn : n = 0
    · simp [hn]
    · exact (harmonic_le_one_add_log n).trans (add_le_add_right (Real.log_le_log
        (by exact_mod_cast Nat.pos_of_ne_zero hn) (by linarith)) 1)
  have hQ : ∑ i ∈ Icc 1 n, 1 / (i : ℝ) ^ 2 ≤ Q :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum _ (by intros; positivity)
  have hQ0 : 0 ≤ Q := tsum_nonneg (fun _ => by positivity)
  have hfac (i : ℕ) (_hi : i ∈ Icc 1 n) : ‖1 + z / (i : ℂ)‖ ^ 2 ≤
      Real.exp (2 * b * (i : ℝ)⁻¹ + M ^ 2 * (1 / (i : ℝ) ^ 2)) := by
    have h : ‖1 + z / (i : ℂ)‖ ^ 2 = 1 + 2 * z.re * (i : ℝ)⁻¹ + ‖z‖ ^ 2 / (i : ℝ) ^ 2 := by
      rw [← Complex.ofReal_natCast i]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
        Complex.add_im, Complex.one_im, zero_add, Complex.div_ofReal_re, Complex.div_ofReal_im]
      ring
    rw [h]
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [add_comm _ 1, ← add_assoc, mul_one_div]
    gcongr
  apply le_of_sq_le_sq _ (by positivity)
  rw [orderCoeff, norm_prod, ← prod_pow]
  refine (prod_le_prod₀ (fun _ _ => sq_nonneg _) hfac).trans ?_
  rw [← Real.exp_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← show (harmonic n : ℝ) = ∑ i ∈ Icc 1 n, (i : ℝ)⁻¹ by simp [harmonic_eq_sum_Icc]]
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, sq (Real.exp _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change _ ≤ (b + M ^ 2 * Q + Real.log _ * b) + (b + M ^ 2 * Q + Real.log _ * b)
  nlinarith [mul_le_mul_of_nonneg_left hH hb, mul_le_mul_of_nonneg_left hQ (sq_nonneg M),
    mul_nonneg (sq_nonneg M) hQ0]

private noncomputable abbrev dirichletWeight (s : ℂ) (n : ℕ) : ℂ := ((n : ℂ) + 1) ^ (-s)

private lemma norm_dirichletWeight (s : ℂ) (n : ℕ) :
    ‖dirichletWeight s n‖ = ((n : ℝ) + 1) ^ (-s.re) := by
  rw [dirichletWeight, ← show (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 by simp,
    norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]

private lemma order_majorant (s : ℂ) {b : ℝ} (hb : 0 ≤ b) (hbs : b < s.re - 1) (M : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n (z : ℂ), z.re ≤ b → ‖z‖ ≤ M →
      ‖dirichletWeight s n * orderCoeff n z‖ ≤ u n := by
  let C := Real.exp (b + M ^ 2 * ∑' i : ℕ, 1 / (i : ℝ) ^ 2)
  have ht : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (b - s.re)) := by
    simpa only [Nat.cast_succ] using (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow.mpr (show b - s.re < -1 by linarith))
  refine ⟨_, ht.mul_left C, fun n z hz hM => ?_⟩
  change ‖dirichletWeight s n * orderCoeff n z‖ ≤ C * ((n : ℝ) + 1) ^ (b - s.re)
  rw [norm_mul, norm_dirichletWeight, sub_eq_add_neg, Real.rpow_add (by positivity),
    ← mul_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right (orderCoeff_bound hb hz hM n) (by positivity)

open HeightOneMultipleZeta

private lemma coeff_row_sum (n : ℕ) (z : ℂ) :
    HasSum (fun j : ℕ => (harmonicCoeff n j : ℂ) * z ^ j) (orderCoeff n z) := by
  classical
  have hf (j : ℕ) (hj : j ∉ range (n + 1)) : (harmonicCoeff n j : ℂ) * z ^ j = 0 := by
    have he : (Icc 1 n).powersetCard j = ∅ := powersetCard_eq_empty.mpr (by simpa using hj)
    simp [harmonicCoeff, he]
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) hf using 1
  unfold orderCoeff
  simp_rw [add_comm (1 : ℂ)]
  rw [prod_add, sum_powerset]
  simp only [Nat.card_Icc, Nat.add_sub_cancel, prod_const_one, mul_one]
  apply sum_congr rfl
  intro j _
  simp only [harmonicCoeff, Complex.ofReal_sum, Complex.ofReal_prod, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_natCast, sum_mul]
  apply sum_congr rfl
  intro T hT
  simp only [div_eq_mul_inv, prod_mul_distrib, prod_const, (mem_powersetCard.mp hT).2,
    one_pow, one_mul, mul_comm]

private lemma row_norm_sum (s z : ℂ) (n : ℕ) :
    HasSum (fun j : ℕ => ‖dirichletWeight s n * ((harmonicCoeff n j : ℂ) * z ^ j)‖)
      (‖dirichletWeight s n‖ * (orderCoeff n (‖z‖ : ℝ)).re) := by
  refine ((Complex.hasSum_re (coeff_row_sum n (‖z‖ : ℝ))).mul_left _).congr_fun fun j => ?_
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (harmonicCoeff_nonneg n j), ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]

private lemma dirichlet_rows (s z : ℂ) :
    ∑' n, dirichletWeight s n * orderCoeff n z = multipleHurwitzZeta (z + 1) s := by
  simp only [multipleHurwitzZeta, dirichletWeight, orderCoeff_eq, mul_comm]

private lemma local_expansion {s z : ℂ} (hz : ‖z‖ < s.re - 1) :
    HasSum (fun j : ℕ => heightOneMultipleZeta s j * z ^ j) (multipleHurwitzZeta (z + 1) s) := by
  let f (n j : ℕ) := dirichletWeight s n * ((harmonicCoeff n j : ℂ) * z ^ j)
  obtain ⟨u, hu, hbound⟩ := order_majorant s (norm_nonneg z) hz ‖z‖
  have hn : Summable (fun p : ℕ × ℕ => ‖f p.1 p.2‖) := by
    apply (summable_prod_of_nonneg (fun p => norm_nonneg (f p.1 p.2))).2
    refine ⟨fun n => (row_norm_sum s z n).summable, hu.of_nonneg_of_le
      (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) (fun n => ?_)⟩
    rw [(row_norm_sum s z n).tsum_eq]
    have h := hbound n (‖z‖ : ℝ) le_rfl (by simp)
    rw [norm_mul] at h
    exact (mul_le_mul_of_nonneg_left (re_le_norm _) (norm_nonneg _)).trans h
  have hf : Summable (Function.uncurry f) := hn.of_norm_bounded (fun _ => le_rfl)
  have hrow n : HasSum (f n) (dirichletWeight s n * orderCoeff n z) :=
    (coeff_row_sum n z).mul_left _
  have hcol j : (∑' n, f n j) = heightOneMultipleZeta s j * z ^ j := by
    rw [heightOneMultipleZeta, ← tsum_mul_right]
    apply tsum_congr
    intro n
    simp [f, harmonicCoeff, dirichletWeight, mul_assoc]
  have h := hf.prod_symm.hasSum.prod_fiberwise fun j =>
    hcol j ▸ (hf.prod_symm.prod_factor j).hasSum
  convert h using 1
  rw [← dirichlet_rows, (hf.hasSum.prod_fiberwise hrow).tsum_eq]
  exact ((Equiv.prodComm ℕ ℕ).tsum_eq (Function.uncurry f)).symm

private noncomputable abbrev depthSeries (s z : ℂ) := ∑' j, heightOneMultipleZeta s j * z ^ j

private lemma depth_analytic {s : ℂ} (hs : 1 < s.re) :
    AnalyticOnNhd ℂ (depthSeries s) (Metric.ball 0 ‖s - 1‖) := by
  intro z hz
  obtain ⟨R, hzR, hRs⟩ := exists_between (mem_ball_zero_iff.mp hz)
  have h := Complex.differentiableOn_tsum_of_summable_norm
    (U := Metric.ball (0 : ℂ) R) (F := fun j w => heightOneMultipleZeta s j * w ^ j)
    (depth_majorant hs ((norm_nonneg z).trans hzR.le) hRs) (fun _ => by fun_prop)
    Metric.isOpen_ball (fun j w hw => by
      rw [norm_mul, norm_pow]
      gcongr
      exact (mem_ball_zero_iff.mp hw).le)
  exact h.analyticOnNhd Metric.isOpen_ball _ (mem_ball_zero_iff.mpr hzR)

private lemma expansion_value {s z : ℂ} (hs : 1 < s.re) (hz : ‖z‖ < ‖s - 1‖)
    (hzs : z.re < s.re - 1) : depthSeries s z = multipleHurwitzZeta (z + 1) s := by
  obtain ⟨b, hb, hbs⟩ := exists_between (max_lt hzs (sub_pos.mpr hs))
  have hb0 : 0 < b := (le_max_right ..).trans_lt hb
  let U := Metric.ball (0 : ℂ) ‖s - 1‖ ∩ {w : ℂ | w.re < b}
  have hU : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_re continuous_const)
  obtain ⟨u, hu, hbound⟩ := order_majorant s hb0.le hbs ‖s - 1‖
  have hdir := Complex.differentiableOn_tsum_of_summable_norm (U := U)
    (F := fun n w => dirichletWeight s n * orderCoeff n w) hu
    (fun n => (orderCoeff_analytic n).differentiableOn.const_mul _) hU
    (fun n w hw => hbound n w hw.2.le (mem_ball_zero_iff.mp hw.1).le)
  simp_rw [dirichlet_rows] at hdir
  have hconn : IsPreconnected U := ((convex_ball (0 : ℂ) _).inter
    (convex_halfSpace_lt Complex.reCLM.isLinear _)).isPreconnected
  apply (depth_analytic hs).mono Set.inter_subset_left |>.eqOn_of_preconnected_of_eventuallyEq
    (hdir.analyticOnNhd hU) hconn (z₀ := 0) ⟨Metric.mem_ball_self ((norm_nonneg z).trans_lt hz),
      by simpa using hb0⟩ _ ⟨mem_ball_zero_iff.mpr hz, (le_max_left ..).trans_lt hb⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (sub_pos.mpr hs)] with w hw
  exact (local_expansion (mem_ball_zero_iff.mp hw)).tsum_eq

/-- **Expansion of the multiple Hurwitz zeta function in height one multiple zeta values.** Let
$r$ and $s$ be complex numbers with $\operatorname{Re} s > 1$, $|r - 1| < |s - 1|$ and
$\operatorname{Re} r < \operatorname{Re} s$. Write $\zeta(s, \{1\}^j)$ for the height one multiple
zeta function and $\zeta_r(s)$ for the multiple Hurwitz zeta function of order $r$. Then the series
$\sum_{j \ge 0} \zeta(s, \{1\}^j) \, (r - 1)^j$ is summable with sum $\zeta_r(s)$.

Source: Paul Thomas Young, *Series of Height One Multiple Zeta Functions*, INTEGERS 24
(2024), Article A43, Theorem 1 (`integers-2024-A43-thm-1`). -/
public theorem hasSum_heightOneMultipleZeta_mul_pow {s r : ℂ} (hs : 1 < s.re)
    (hr : ‖r - 1‖ < ‖s - 1‖) (hrs : r.re < s.re) :
    HasSum (fun j : ℕ => heightOneMultipleZeta s j * (r - 1) ^ j) (multipleHurwitzZeta r s) := by
  have h := expansion_value hs hr (by simpa using hrs)
  rw [sub_add_cancel] at h
  rw [← h]
  exact ((depth_majorant hs (norm_nonneg _) hr).of_norm_bounded
    (fun j => (by simp only [norm_mul, norm_pow, le_refl]))).hasSum

end MetaMathlibExt
