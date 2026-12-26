/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.BlockSignIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Linarith

open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

-- Jiří Lebl, Basic Analysis I, v6.3, §5.5, Exercise 5.5.8, p. 225: the Cauchy criterion
-- on the half-line. Both cutoffs are real, not just integers. The local interval-integrability
-- hypothesis suffices for the Riemann-integrable case in the exercise.
private lemma tail_criterion {f : ℝ → ℝ} (hf : ∀ r ≥ 0, IntervalIntegrable f volume 0 r) :
    (∃ L, Tendsto (fun r => ∫ x in 0..r, f x) atTop (𝓝 L)) ↔
    ∀ ε > 0, ∃ M : ℝ, ∀ a ≥ M, ∀ b > a, |∫ x in a..b, f x| < ε := by
  let F (r : ℝ) := ∫ x in 0..r, f x
  have he {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : F b - F a = ∫ x in a..b, f x :=
    integral_interval_sub_left (hf b hb) (hf a ha)
  change (∃ L, Tendsto F atTop (𝓝 L)) ↔ _
  rw [← cauchy_map_iff_exists_tendsto]; change CauchySeq F ↔ _; rw [Metric.cauchySeq_iff]
  constructor
  · intro H ε hε; obtain ⟨N,hN⟩ := H ε hε
    refine ⟨max N 0, fun a ha b hb => ?_⟩
    have hNa := (le_max_left N 0).trans ha; have hza := (le_max_right N 0).trans ha
    simpa only [Real.dist_eq, he hza (hza.trans hb.le)] using hN b (hNa.trans hb.le) a hNa
  · intro H ε hε; obtain ⟨M,hM⟩ := H ε hε
    refine ⟨max M 0, fun a ha b hb => ?_⟩
    have ord {x y : ℝ} (hx : max M 0 ≤ x) (hxy : x < y) : dist (F y) (F x) < ε := by
      have hz := (le_max_right M 0).trans hx
      rw [Real.dist_eq, he hz (hz.trans hxy.le)]; exact hM x ((le_max_left M 0).trans hx) y hxy
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [dist_comm]; exact ord ha hab
    · simpa using hε
    · exact ord hb hba

private noncomputable def wave (x : ℝ) := 2 * π * cos (2 * π * x)
private lemma wave_cont : Continuous wave := by unfold wave; fun_prop
private lemma wave_int (a b : ℝ) : (∫ x in a..b, wave x) = sin (2*π*b) - sin (2*π*a) := by
  apply integral_eq_sub_of_hasDerivAt _ (wave_cont.intervalIntegrable ..)
  intro x _; simpa [wave, mul_comm] using ((hasDerivAt_id' x).const_mul (2*π)).sin
private lemma wave_mass (n : ℕ) : (∫ x in (n : ℝ)..(n+1), wave x) = 0 := by
  rw [wave_int, show 2*π*(↑n+1) = 2*π*↑n + 2*π by ring, sin_add_two_pi, sub_self]
private lemma wave_quarter (n : ℕ) : (∫ x in (n : ℝ)..(n+1/4), wave x) = 1 := by
  rw [wave_int, show 2*π*(↑n+1/4) = π/2 + ↑n*(2*π) by ring, sin_add_nat_mul_two_pi,
    show 2*π*↑n = 0 + ↑n*(2*π) by ring, sin_add_nat_mul_two_pi, sin_zero, sin_pi_div_two, sub_zero]

-- All full block masses vanish. Nevertheless a quarter-block excursion is always one,
-- so even the canonical test (which uses +1, not 0, on these blocks) fails.
example : (∀ n : ℕ, (∫ x in (n : ℝ)..(n+1), wave x) = 0) ∧
    ¬ (∀ c : ℕ → ℝ, (∀ n, |c n| ≤ 1) → ∃ L, Tendsto
      (fun R => ∫ x in 0..R, c (⌈x⌉₊ - 1) * wave x) atTop (𝓝 L)) := by
  refine ⟨wave_mass, fun H => ?_⟩
  have hf := fun (R : ℝ) (_ : 0 ≤ R) => wave_cont.intervalIntegrable (μ := volume) 0 R
  have ht := (block_multiplier_convergence_iff_sign hf).mp H
  have h : ∃ L, Tendsto (fun R => ∫ x in 0..R, wave x) atTop (𝓝 L) := by simpa [wave_mass] using ht
  obtain ⟨M,hM⟩ := (tail_criterion hf).mp h 1 zero_lt_one
  obtain ⟨n,hn⟩ := exists_nat_ge M; have he := hM n hn (n+1/4) (by linarith)
  rw [wave_quarter n, abs_one] at he; exact lt_irrefl _ he

example : ¬ TendstoUniformlyOn (fun R (c : ℕ → ℝ) => ∫ x in 0..R, c (⌈x⌉₊ - 1) * wave x)
    (fun _ => 0) atTop {c | ∀ n, |c n| ≤ 1} := by
  intro h
  have hf := fun (R : ℝ) (_ : 0 ≤ R) => wave_cont.intervalIntegrable (μ := volume) 0 R
  have hb := ((block_multiplier_uniform_iff hf).mp (by simpa [wave_mass] using h)).2
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb 1 zero_lt_one)
  have he := hN N le_rfl (N+1/4) (by constructor <;> linarith)
  rw [wave_quarter N, abs_one] at he; exact lt_irrefl _ he

-- For exp(−x) each incomplete integral is bounded by exp(−n), and the full masses form
-- a geometric sequence. The same tail estimate works for every multiplier at once.
private lemma exp_int (a b : ℝ) : (∫ x in a..b, exp (-x)) = exp (-a) - exp (-b) := by
  rw [integral_comp_neg exp, integral_exp]

example : TendstoUniformlyOn (fun R (c : ℕ → ℝ) => ∫ x in 0..R, c (⌈x⌉₊ - 1) * exp (-x))
    (fun c => ∑' n : ℕ, c n * (exp (-(n : ℝ)) - exp (-(n+1 : ℝ)) )) atTop
      {c | ∀ n, |c n| ≤ 1} := by
  have hf : ∀ R ≥ 0, IntervalIntegrable (fun x => exp (-x)) volume 0 R := fun R _ =>
    (continuous_exp.comp continuous_neg).intervalIntegrable 0 R
  simp_rw [← exp_int (↑_ : ℝ) (↑_ + 1)]
  apply (block_multiplier_uniform_iff hf).mpr
  have ht (n : ℕ) : exp (-(n : ℝ)) = exp (-1) ^ n := by simpa using exp_natCast_mul n (-1)
  constructor
  · have hg := summable_geometric_of_lt_one (exp_pos (-1)).le (exp_lt_one_iff.mpr (by norm_num))
    apply hg.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
    rw [exp_int, abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))), ← ht]
    exact sub_le_self _ (exp_pos _).le
  · intro ε hε
    have hlim := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have H := hlim.eventually (gt_mem_nhds hε)
    filter_upwards [H] with n hn; intro r hr
    rw [exp_int, abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg hr.1)))]
    exact (sub_le_self _ (exp_pos _).le).trans_lt hn

example : ∀ c : ℕ → ℝ, (∀ n, |c n| ≤ 1) → ∃ L, Tendsto
    (fun R => ∫ x in 0..R, c (⌈x⌉₊ - 1) * exp (-x)) atTop (𝓝 L) := by
  have hf : ∀ R ≥ 0, IntervalIntegrable (fun x => exp (-x)) volume 0 R := fun R _ =>
    (continuous_exp.comp continuous_neg).intervalIntegrable 0 R
  apply (block_multiplier_convergence_iff_sign hf).mpr
  have hpos (n : ℕ) : ¬ (∫ x in (n : ℝ)..(n+1), exp (-x)) < 0 := by
    rw [exp_int]; exact not_lt.mpr (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))
  refine ⟨1, ?_⟩
  simp only [hpos, ite_false, one_mul]
  simpa only [exp_int, neg_zero, exp_zero, sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_atTop_nhds_zero
