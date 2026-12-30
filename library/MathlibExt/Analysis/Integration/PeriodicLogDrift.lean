/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Logarithmic drift for a periodic numerator -/

public section

open Set Filter MeasureTheory Real intervalIntegral
open scoped Topology

namespace Function.Periodic

private lemma square_tail {F : ℝ → ℝ} (hc : Continuous F) {M : ℝ} (hM : ∀ t, |F t| ≤ M)
    {R : ℝ} (hR : 0 < R) : IntegrableOn (fun t => F t / t ^ 2) (Ioi R) ∧
      |∫ t in Ioi R, F t / t ^ 2| ≤ M / R := by
  have he {t : ℝ} (ht : 0 < t) : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by rw [rpow_neg ht.le, rpow_two]
  have hbound (t : ℝ) (ht : R < t) : ‖F t / t ^ 2‖ ≤ M * t ^ (-2 : ℝ) := by
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t), he (hR.trans ht), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hM _) (sq_nonneg _)
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR).const_mul M
  have hg : IntegrableOn (fun t => F t / t ^ 2) (Ioi R) := by
    apply hi.mono' (hc.measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hbound)
  refine ⟨hg, ?_⟩
  calc
    _ ≤ ∫ t in Ioi R, ‖F t / t ^ 2‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi R, M * t ^ (-2 : ℝ) := setIntegral_mono_on hg.norm hi measurableSet_Ioi hbound
    _ = _ := by
      rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hR]
      norm_num [rpow_neg hR.le, div_eq_mul_inv]

/-- **Logarithmic drift of the integral of a periodically modulated reciprocal.** Let $g$ be a
continuous real function with period $T>0$ and let $m=T^{-1}\int_0^T g(t)\,dt$. There exist
constants $C$ and $B\ge0$ such that for every $R\ge1$,
$$\left|\int_1^R \frac{g(t)}{t}\,dt -m\log R-C\right|\le \frac{B}{R}.$$

Source: proved here. -/
theorem exists_log_drift_bound {g : ℝ → ℝ} {T : ℝ} (hp : Function.Periodic g T) (hT : 0 < T)
    (hg : Continuous g) : ∃ C B : ℝ, 0 ≤ B ∧ ∀ R ≥ 1,
      |(∫ t in (1 : ℝ)..R, g t / t) - ((∫ t in (0 : ℝ)..T, g t) / T) * log R - C| ≤ B / R := by
  let m := (∫ t in (0 : ℝ)..T, g t) / T
  let f (t : ℝ) := g t - m
  have hfc : Continuous f := hg.sub continuous_const
  have hfp : Function.Periodic f T := fun t => by simp only [f, hp t]
  let F (t : ℝ) := ∫ u in (0 : ℝ)..t, f u
  have hder (t : ℝ) : HasDerivAt F (f t) t := (hfc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hzero : (∫ u in (0 : ℝ)..T, f u) = 0 := by
    dsimp only [f]; rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [m]; field_simp; ring
  have hFp : Function.Periodic F T := fun t => by
    simpa only [F, zero_add, hzero, add_zero] using
      hfp.intervalIntegral_add_eq_add 0 t (fun a b => hfc.intervalIntegrable a b)
  obtain ⟨M, hM'⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (hFp.isBounded_of_continuous hT.ne' hFc)
  have hM (t : ℝ) : |F t| ≤ M := by simpa [Real.dist_eq] using hM' (mem_range_self t)
  let A (t : ℝ) := F t / t ^ 2
  let C := (∫ t in Ioi 1, A t) - F 1
  refine ⟨C, 2 * M, by linarith [hM 1, abs_nonneg (F 1)], fun R hR => ?_⟩
  have hpos := zero_lt_one.trans_le hR
  have hn (t : ℝ) (ht : t ∈ uIcc 1 R) : t ≠ 0 := by
    rw [uIcc_of_le hR] at ht; exact (zero_lt_one.trans_le ht.1).ne'
  have hi : IntervalIntegrable (fun t => g t / t) volume 1 R :=
    (hg.continuousOn.div continuousOn_id hn).intervalIntegrable
  have hj : IntervalIntegrable A volume 1 R :=
    (hFc.continuousOn.div (continuous_pow 2).continuousOn
      (fun t ht => pow_ne_zero _ (hn t ht))).intervalIntegrable
  have he (t : ℝ) (ht : t ∈ uIcc 1 R) : HasDerivAt (fun t => m * log t + F t / t)
      (g t / t - A t) t := by
    convert ((hasDerivAt_log (hn t ht)).const_mul m).add
      ((hder t).div (hasDerivAt_id' t) (hn t ht)) using 1
    dsimp [f, A]; field_simp [hn t ht]; ring
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt he (hi.sub hj)
  change (∫ t in (1 : ℝ)..R, g t / t - A t) = _ at heq
  rw [intervalIntegral.integral_sub hi hj] at heq
  simp only [log_one, mul_zero, div_one, zero_add] at heq
  have ht := square_tail hFc hM hpos
  have hsplit := integral_interval_add_Ioi (f := A) (square_tail hFc hM zero_lt_one).1 ht.1
  have herr : (∫ t in (1 : ℝ)..R, g t / t) - m * log R - C = F R / R - ∫ t in Ioi R, A t := by
    dsimp only [C]; linarith
  rw [herr]
  calc
    _ ≤ |F R / R| + |∫ t in Ioi R, A t| := abs_sub _ _
    _ ≤ M / R + M / R := add_le_add (by rw [abs_div, abs_of_pos hpos]; gcongr; exact hM R) ht.2
    _ = _ := by ring

/-- **The period mean is the unique logarithmic subtraction giving a finite limit.**
Let $g$ be a continuous real function of period $T>0$. For a real number $d$, the difference
$\int_1^R g(t)/t\,dt-d\log R$ has a finite limit as $R\to\infty$ if and only if
$d=T^{-1}\int_0^T g(t)\,dt$.

Source: proved here. -/
theorem exists_limit_sub_log_iff {g : ℝ → ℝ} {T : ℝ} (hp : Function.Periodic g T)
    (hT : 0 < T) (hg : Continuous g) (d : ℝ) :
    (∃ L : ℝ, Tendsto (fun R : ℝ => (∫ t in (1 : ℝ)..R, g t / t) - d * log R) atTop (𝓝 L)) ↔
      d = (∫ t in (0 : ℝ)..T, g t) / T := by
  let m := (∫ t in (0 : ℝ)..T, g t) / T
  let H (R : ℝ) := ∫ t in (1 : ℝ)..R, g t / t
  obtain ⟨C, B, _, hB⟩ := hp.exists_log_drift_bound hT hg
  have h₀ : Tendsto (fun R => H R - m * log R - C) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_id.const_div_atTop B)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact hB R hR
  have hlim : Tendsto (fun R => H R - m * log R) atTop (𝓝 C) := by
    simpa only [sub_add_cancel, zero_add] using h₀.add_const C
  constructor
  · rintro ⟨L, hd⟩
    have hdiff : Tendsto (fun R : ℝ => (m - d) * log R) atTop (𝓝 (L - C)) := by
      convert hd.sub hlim using 1
      funext R; dsimp only [H]; ring
    have hconst : Tendsto (fun _ : ℝ => m - d) atTop (𝓝 0) := by
      apply (hdiff.div_atTop tendsto_log_atTop).congr'
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
      change (m - d) * log R / log R = m - d
      field_simp [(log_pos hR).ne']
    have he := tendsto_nhds_unique hconst (tendsto_const_nhds (x := m - d))
    change d = m; linarith
  · rintro rfl; exact ⟨C, hlim⟩

end Function.Periodic
