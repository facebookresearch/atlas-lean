/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Renewal.GeometricSumLimit
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-! # Random and dependent retention clocks -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset Real
open ProbabilityTheory.RareRenewal
open scoped ENNReal NNReal Topology _root_.unitInterval

namespace MathlibExtTest.GeometricSumLimit

private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private abbrev ν := bernoulliMeasure true false half
private abbrev μ := Measure.infinitePi (fun _ : ℕ ↦ ν)
private def mark (j : ℕ) (w : ℕ → Bool) := w j
private lemma marks (i : ℕ) : HasLaw (mark i) ν μ :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).hasLaw
private lemma mind : iIndepFun mark μ :=
  iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
private lemma prob (i : ℕ) : μ.real {w | mark i w = true} = half := by
  rw [(marks i).measureReal_eq (p := fun b ↦ b = true) (measurableSet_singleton _)]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)
private def gap (b : Bool) : ℝ := if b then 2 else 0
private def R : RenewalProcess μ where
  gap i w := gap (w i)
  measurable_gap i := (measurable_of_finite gap).comp (measurable_pi_apply i)
  gap_nonneg i w := by unfold gap; split_ifs <;> norm_num
  indep_gap := iIndepFun_infinitePi (X := fun _ ↦ gap) (fun _ ↦ measurable_of_finite gap)
  identDistrib_gap i :=
    ((hasLaw_map (measurable_of_finite gap).aemeasurable).comp (marks i)).identDistrib
    ((hasLaw_map (measurable_of_finite gap).aemeasurable).comp (marks 0))
  measure_gap_pos := by
    have eq : {w : ℕ → Bool | 0 < gap (w 0)} = {w | mark 0 w = true} := by
      ext w; cases h : w 0 <;> simp [gap, mark, h]
    rw [eq, ← ofReal_measureReal (measure_ne_top _ _), prob]; norm_num [half]

-- If every positive gap is kept and every zero gap rejected, there is no independence
-- between gaps and marks. The first retained time is exactly two, not a geometric
-- mixture of the *unconditional* epochs at this fixed probability.
example : (∀ᵐ w ∂μ, PoissonProcess.arrivalTime R.gap (failures mark w + 1) w = 2) ∧
    (∀ᵐ w ∂μ, PoissonProcess.thinning (PoissonProcess.count R.gap) mark 2 w ≠ 0) := by
  have ⟨ae, _⟩ := first_mark_law mark (fun k ↦ measurable_pi_apply k) (p := half)
    (by norm_num [half]) mind prob
  have eq : ∀ᵐ w ∂μ, PoissonProcess.arrivalTime R.gap (failures mark w + 1) w = 2 := by
    filter_upwards [ae] with w h
    classical
    have j : failures mark w = Nat.find h := by simp [failures, h]
    rw [PoissonProcess.arrivalTime_succ, j]
    change (∑ i ∈ range (Nat.find h), gap (w i)) + gap (w (Nat.find h)) = 2
    rw [sum_eq_zero (fun i hi ↦ by
        have no := Nat.find_min h (mem_range.mp hi)
        simpa [gap, mark] using (show w i = false by simpa [mark] using no)),
      show w (Nat.find h) = true from Nat.find_spec h]; norm_num [gap]
  refine ⟨eq, ?_⟩; filter_upwards [eq, thinned_void R mark ae] with w hw hv
  rw [ne_eq, hv 2, hw]; norm_num

-- The endpoint p=1 is immediate success; the off-by-one cannot be dropped in the
-- finite-p law. At p=1/2 the first two exponential-clock bins can be checked at a tie.
example (x : ℝ) : clockFailures 1 x = 0 := by simp [clockFailures]
example : clockFailures half (log 2) = 0 ∧ clockFailures half (2 * log 2) = 1 := by
  have h : -log (1 - (half : ℝ)) = log 2 := by norm_num [half, log_div]
  have pos := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold clockFailures; rw [h]; norm_num [half, pos.ne']

-- A geometric index can be perfectly dependent on the epochs at every n. Here the
-- exponential clock itself is added to every positive epoch; S_k/k still tends to one.
example : letI := isProbabilityMeasure_expMeasure (r := 1) one_pos
    let p (n : ℕ) : I := ⟨1 / ((n : ℝ) + 1), by positivity,
      by apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    TendstoInDistribution (fun n x ↦ (p n : ℝ) * ((clockFailures (p n) x + 1 : ℕ) + x)) atTop id
      (fun _ ↦ expMeasure 1) (expMeasure 1) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
  intro p
  have limits (x : ℝ) : Tendsto (fun k : ℕ ↦ ((k : ℝ) + x) / k) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_atTop_nhds_zero_nat.const_mul x)
    rw [mul_zero, add_zero] at h; apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk; field_simp
  have H := geometric_sum_limit (μ := expMeasure 1) (fun (k : ℕ) (x : ℝ) ↦ (k : ℝ) + x)
    (fun _ ↦ by fun_prop)
    zero_lt_one (ae_of_all _ limits) p (fun n ↦ by dsimp [p]; positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n ↦ clockFailures (p n))
    (fun n ↦ (clock_coupling (show 0 < (p n : ℝ) by dsimp [p]; positivity)).1)
  simpa using H

-- For two deterministic renewal opportunities, independent marking at rate 1/2 gives
-- void probability 1/4. This uses the exact finite-retention law, not a limiting formula.
example : μ.real {w | PoissonProcess.thinning (fun _ _ ↦ 2) mark 1 w = 0} = 1 / 4 := by
  have h := thinning_void_mass (μ := μ) (fun _ _ ↦ 2) 1 measurable_const mark
    (fun i ↦ measurable_pi_apply i) half mind prob (indepFun_const_left _ _)
  rw [h, integral_const]; norm_num [half]

-- A deterministic count is independent of the whole mark sequence, but the PGF formula
-- still fails if the two marks are copies of one fair bit: the void has mass 1/2, not 1/4.
example : μ.real {w | PoissonProcess.thinning (fun _ _ ↦ 2) (fun _ ↦ mark 0) 1 w = 0} =
    1 / 2 := by
  have eq : {w | PoissonProcess.thinning (fun _ _ ↦ 2) (fun _ ↦ mark 0) 1 w = 0} =
      {w | mark 0 w = true}ᶜ := by
    ext w; cases h : mark 0 w <;> simp [PoissonProcess.thinning, h]
  have meas : MeasurableSet {w | mark 0 w = true} :=
    (measurable_pi_apply 0 : Measurable (mark 0)) (measurableSet_singleton true)
  rw [eq, probReal_compl_eq_one_sub meas, prob]
  norm_num [half]

-- With no marks, the default failure index is zero. Its epoch is at most two even
-- though the thinned count is zero there. Eventual success cannot be omitted.
example (w : ℕ → Bool) :
    PoissonProcess.thinning (PoissonProcess.count R.gap) (fun _ _ ↦ false) 2 w = 0 ∧
    PoissonProcess.arrivalTime R.gap (failures (fun _ _ ↦ false) w + 1) w ≤ 2 := by
  constructor
  · simp [PoissonProcess.thinning]
  · simp [failures, PoissonProcess.arrivalTime, R, gap]; split <;> norm_num

-- A genuine rare-mark sequence on i.i.d. exponentials: keep exactly the short gaps
-- X_i ≤ 1/(n+1). Thus the marks are independent across points within a row, but are
-- completely determined by the interarrival being marked.
private instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
private abbrev Q := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
private def g (x : ℝ) := max x 0
private lemma gm : Measurable g := measurable_id.max measurable_const
private lemma xl (i : ℕ) : HasLaw (fun w : ℕ → ℝ ↦ w i) (expMeasure 1) Q :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) i).hasLaw
private lemma expo_positive : ∀ᵐ x ∂expMeasure 1, 0 < x := by
  have h := measureReal_le_of_hasLaw_expMeasure one_pos (HasLaw.id (μ := expMeasure 1))
    (x := 0) le_rfl
  rw [ae_iff]; change expMeasure 1 {x | ¬ 0 < x} = 0
  rw [show {x : ℝ | ¬0 < x} = {x | id x ≤ 0} by ext; simp,
    ← ofReal_measureReal (measure_ne_top _ _), h]; simp
private def expGaps : RenewalProcess Q where
  gap i w := g (w i)
  measurable_gap i := gm.comp (measurable_pi_apply i)
  gap_nonneg _ _ := le_max_right ..
  indep_gap := iIndepFun_infinitePi (X := fun _ ↦ g) (fun _ ↦ gm)
  identDistrib_gap i := ((hasLaw_map gm.aemeasurable).comp (xl i)).identDistrib
    ((hasLaw_map gm.aemeasurable).comp (xl 0))
  measure_gap_pos := by
    have ae := ((xl 0).ae_iff (measurableSet_setOfPred.mp measurableSet_Ioi)).mpr expo_positive
    have hg : ∀ᵐ w ∂Q, w ∈ {z : ℕ → ℝ | 0 < g (z 0)} :=
      ae.mono (fun w h ↦ h.trans_le (le_max_left ..))
    exact zero_lt_one.trans_eq
      ((mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const
        (gm.comp (measurable_pi_apply 0)))).mp hg).symm
private lemma integral_g : Integrable (expGaps.gap 0) Q :=
  by
  apply ((xl 0).integrable (integrable_id_expMeasure one_pos)).congr
  exact (((xl 0).ae_iff (measurableSet_setOfPred.mp measurableSet_Ioi)).mpr expo_positive).mono
    (fun _ hx ↦ (max_eq_left hx.le).symm)
private def threshold (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
private def probShort (n : ℕ) : I := ⟨1 - exp (-threshold n),
    sub_nonneg.mpr (exp_le_one_iff.mpr (by apply neg_nonpos.mpr; dsimp [threshold]; positivity)),
    by linarith [exp_pos (-threshold n)]⟩
private def short (n i : ℕ) (w : ℕ → ℝ) := decide (w i ≤ threshold n)
private lemma short_m (n : ℕ) : Measurable (fun u : ℝ ↦ decide (u ≤ threshold n)) :=
  measurable_to_bool (by
    have eq : (fun u : ℝ ↦ decide (u ≤ threshold n)) ⁻¹' {true} = Set.Iic (threshold n) := by
      ext; simp
    rw [eq]; exact measurableSet_Iic)
example : TendstoInDistribution (fun n w ↦ (probShort n : ℝ) *
      PoissonProcess.arrivalTime expGaps.gap (failures (short n) w + 1) w)
    atTop id (fun _ ↦ Q) (expMeasure 1) := by
  have mp : expGaps.meanGap.toReal = 1 := by
    rw [expGaps.meanGap_eq_of_integrable integral_g,
      ENNReal.toReal_ofReal (integral_nonneg (expGaps.gap_nonneg 0))]
    change (∫ w, g (w 0) ∂Q) = 1
    rw [← integral_map (xl 0).aemeasurable gm.aestronglyMeasurable, (xl 0).map_eq]
    calc
      _ = ∫ x, id x ∂expMeasure 1 :=
        integral_congr_ae (expo_positive.mono fun _ hx ↦ max_eq_left hx.le)
      _ = _ := by simpa only [id_eq, inv_one] using integral_id_expMeasure one_pos
  have hp (n : ℕ) : 0 < (probShort n : ℝ) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by apply neg_neg_of_pos; dsimp [threshold]; positivity))
  have tt : Tendsto threshold atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun n ↦ (probShort n : ℝ)) atTop (𝓝 0) := by
    simpa [probShort, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (continuous_exp.continuousAt.tendsto.comp tt.neg)
  have H := thinning_limit expGaps (expGaps.isPositiveRecurrent_iff_integrable.mpr integral_g)
    probShort hp hl short
    (fun n i ↦ (short_m n).comp (measurable_pi_apply i))
    (fun n ↦ iIndepFun_infinitePi (X := fun _ x ↦ decide (x ≤ threshold n)) fun _ ↦ short_m n)
    (fun n i ↦ by
      have eq := measureReal_le_of_hasLaw_expMeasure one_pos (xl i) (x := threshold n)
        (by dsimp [threshold]; positivity)
      simpa [short, probShort] using eq)
  simpa only [mp, div_one] using H

end MathlibExtTest.GeometricSumLimit
