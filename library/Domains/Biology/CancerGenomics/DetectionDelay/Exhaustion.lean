/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.BoxEstimate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exhaustion by absorbing cylinders

For a finite delay, the cutoff durations approach the delay from below because
every compact interval strictly before detection eventually lies in the core.
Pass to expectations using the stopped rewards. They are integrable by the
stopped identity and the error relative to the cutoff durations tends to zero.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal
open Domains.Biology.CancerGenomics.BiomarkerSheddingSDE

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
variable {W : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} {η σ : ℝ} {n : ℕ → ℝ}

/-- As the box size tends to infinity, a fixed interval with negative right endpoint
lies strictly inside the box and in the core, and the cap exceeds any fixed time. -/
theorem eventually_core (hn : Tendsto n atTop atTop) (T l : ℝ) {r : ℝ} (hr : r < 0) :
    ∀ᶠ j in atTop, T < n j ∧ Icc l r ⊆ Ioo (-n j) 0 ∧
      Icc l r ⊆ Icc (-n j + 1 / n j) (-(1 / n j)) := by
  have h : Tendsto (fun j => 1 / n j) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hn
  filter_upwards [hn.eventually_gt_atTop T, hn.eventually_gt_atTop (1 - l),
    h.eventually (gt_mem_nhds (neg_pos.mpr hr)), h.eventually (gt_mem_nhds one_pos)]
    with j hj h₁ h₂ h₃
  exact ⟨hj, fun y hy => ⟨by linarith [hy.1], hy.2.trans_lt hr⟩,
    fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

variable (b : ∀ j, Cylinder f η σ (n j))

private theorem duration_limit (hn : Tendsto n atTop atTop) {C : ℝ≥0 → Ω → ℝ} {a : ℝ≥0}
    {ω : Ω} {Y : ℝ → ℝ} (hc : Continuous Y) (he : ∀ s : ℝ≥0, exp (Y s) = C s ω)
    (hy : Y a < 0) (hd : detectionDelay C a ω ≠ ⊤) :
    Tendsto (fun j => (b j).duration a Y) atTop (𝓝 (detectionDelay C a ω).toReal) := by
  have hb : ∀ᶠ j in atTop, (b j).duration a Y ∈ Icc 0 (detectionDelay C a ω).toReal := by
    filter_upwards [eventually_core hn a (Y a) hy] with j hj
    have hi := (b j).duration_bounds hc hj.1 (hj.2.1 (left_mem_Icc.mpr le_rfl))
    have hu := ENNReal.toReal_mono hd (logExit_le_delay he a (n j) (-n j))
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (exitAt_mem hj.1.le _ _ _).1)] at hu
    exact ⟨hi.1, hi.2.trans hu⟩
  refine tendsto_order.mpr ⟨?_, fun _ hr => hb.mono fun _ h => h.2.trans_lt hr⟩
  intro r hr
  by_cases h0 : r < 0
  · exact hb.mono fun _ h => h0.trans_le h.1
  obtain ⟨d, hd₁, hd₂⟩ := exists_between hr
  have hd₀ := (not_lt.mp h0).trans hd₁.le
  have hd' := (ENNReal.ofReal_lt_iff_lt_toReal hd₀ hd).mpr hd₂
  have hneg := negative_before_delay he hy (d := d.toNNReal)
    (by rw [← ENNReal.ofReal_coe_nnreal, coe_toNNReal _ hd₀]; exact hd')
  rw [coe_toNNReal _ hd₀] at hneg
  have hle : (a : ℝ) ≤ a + d := le_add_of_nonneg_right hd₀
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hle) hc.continuousOn
  obtain ⟨v, hv, hv'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hle) hc.continuousOn
  filter_upwards [eventually_core hn (a + d) (Y u) (hneg v hv)] with j hj
  have in_range (s) (hs : s ∈ Icc (a : ℝ) (a + d)) : Y s ∈ Icc (Y u) (Y v) := ⟨hu hs, hv' hs⟩
  let τ := exitAt Y a (n j) (-n j) 0
  have hdτ : (a : ℝ) + d < τ := (lt_exitAt_iff hc ⟨hle, hj.1⟩).mpr
    (fun s hs => hj.2.1 (in_range s hs))
  have hχ : (∫ s in (a : ℝ)..(a + d), (b j).χ (Y s)) = d := by
    have eq : EqOn (fun s => (b j).χ (Y s)) (fun _ => (1 : ℝ)) (uIcc (a : ℝ) (a + d)) := by
      rw [uIcc_of_le hle]
      exact fun s hs => ((b j).data.core a ⟨a.coe_nonneg, hle.trans hj.1.le⟩ _
        (hj.2.2 (in_range s hs))).1
    rw [intervalIntegral.integral_congr eq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hi := hj.2.1 (in_range a (left_mem_Icc.mpr hle))
  apply hd₁.trans_le
  rw [← hχ]
  apply intervalIntegral.integral_mono_interval le_rfl hle hdτ.le _
    (((b j).data.cutoff.1.comp hc).intervalIntegrable ..)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact ((b j).data.cutoff.2 _ (through_exit hc (hle.trans_lt hj.1) hi ⟨hs.1.le, hs.2⟩)).1

variable [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
  (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W)
  (hInd : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P)
  (hf : ContDiff ℝ 1 f) (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s) (hσ : 0 < σ)

include hW hWc hWF hInd hf hf0 hσ in
/-- On a probability space let an adapted pre-Brownian driver have continuous paths
and increments independent of the past. For `C¹` input nonnegative on `[0,∞)` and
positive noise, fix a nonnegative start time and log level `x < 0`. If the explicit
path from `exp x` has finite mean delay, then the
unweighted cylinder values converge to it as the sizes tend to infinity. Every
box of size at least two containing the start in its interior in space and before
its cap has absolute value there at most the mean plus one. -/
theorem cylinder_limit (hn : Tendsto n atTop atTop) {a x : ℝ} (ha : 0 ≤ a) (hx : x < 0)
    (hd : (∫⁻ ω, detectionDelay (started W f η σ a.toNNReal (exp x)) a.toNNReal ω ∂P) ≠ ⊤) :
    let m := (∫⁻ ω, detectionDelay (started W f η σ a.toNNReal (exp x)) a.toNNReal ω ∂P).toReal
    Tendsto (fun j => (b j).value a x) atTop (𝓝 m) ∧
      ∀ j, 2 ≤ n j → a < n j → -n j < x → |(b j).value a x| ≤ m + 1 := by
  let C := started W f η σ a.toNNReal (exp x)
  let D := detectionDelay C a.toNNReal
  let Y := logPath W f η σ a.toNNReal (exp x)
  let Z := fun j ω => (b j).reward a (Y ω)
  have hm : Measurable D := started_delay_measurable hWc hWF hf.continuous hf0
    ⟨exp_pos _, exp_lt_one_iff.mpr hx⟩ η σ a.toNNReal
  have he := ae_lt_top hm hd
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hd
  have hmean := integral_toReal hm.aemeasurable he
  have hc (ω) : Continuous (Y ω) := (logPath_driven hWc hf.continuous hf0 (exp_pos x)
    η σ a.toNNReal a.toNNReal ω).path
  have hy (ω) : Y ω a = x := by
    have h := logPath_start W f η σ a.toNNReal (exp x) ω
    rwa [coe_toNNReal _ ha, log_exp] at h
  have ok : ∀ᶠ j in atTop, 2 ≤ n j ∧ a < n j ∧ -n j < x := by
    filter_upwards [hn.eventually_ge_atTop 2, hn.eventually_gt_atTop a,
      hn.eventually_gt_atTop (-x)] with j hj hj' hj'' using ⟨hj, hj', by linarith⟩
  have estimate (j) (hj : 2 ≤ n j) (hat : a < n j) (hy' : -n j < x) (ω) :
      |Z j ω - (b j).duration a (Y ω)| ≤ 1 / n j :=
    (b j).reward_error hf hσ hj ((b j).value_bound hW hWc hWF hInd hf hf0 hσ hj)
      (hc ω) ha hat (by rw [hy]; exact ⟨hy', hx⟩)
  have bound (j) (hj : 2 ≤ n j) (hat : a < n j) (hy' : -n j < x) :
      ∀ᵐ ω ∂P, ‖Z j ω‖ ≤ (D ω).toReal + 1 := by
    filter_upwards [he] with ω hω
    have hu := ENNReal.toReal_mono hω.ne (logExit_le_delay
      (exp_logPath hf0 (exp_pos x) W η σ a.toNNReal ω) a.toNNReal (n j) (-n j))
    rw [coe_toNNReal _ ha, ENNReal.toReal_ofReal (sub_nonneg.mpr (exitAt_mem hat.le _ _ _).1)]
      at hu
    change exitAt (Y ω) a (n j) (-n j) 0 - a ≤ (D ω).toReal at hu
    have h₁ := (b j).duration_bounds (hc ω) hat (by rw [hy]; exact ⟨hy', hx⟩)
    have h₂ := abs_le.mp (estimate j hj hat hy' ω)
    have h₃ : 1 / n j ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have mean (j) (ha' : a < n j) (hx' : -n j < x) :
      Integrable (Z j) P ∧ (∫ ω, Z j ω ∂P) = (b j).value a x :=
    (b j).expectation hW hWc hWF hInd hf hf0 hσ ha ha' ⟨hx', hx⟩
  have ht : Tendsto (fun j => 1 / n j) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hn
  change Tendsto _ _ (𝓝 (∫⁻ ω, D ω ∂P).toReal) ∧ _
  constructor
  · rw [← hmean]
    have hz : ∀ᵐ ω ∂P, Tendsto (fun j => Z j ω) atTop (𝓝 (D ω).toReal) := by
      filter_upwards [he] with ω hω
      have hl := duration_limit b hn (hc ω) (exp_logPath hf0 (exp_pos x) W η σ a.toNNReal ω)
        (by rw [coe_toNNReal _ ha, hy]; exact hx) hω.ne
      rw [coe_toNNReal _ ha] at hl
      have hlo := hl.sub ht
      have hhi := hl.add ht
      rw [sub_zero] at hlo
      rw [add_zero] at hhi
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [ok] with j hj
        linarith [(abs_le.mp (estimate j hj.1 hj.2.1 hj.2.2 ω)).1]
      · filter_upwards [ok] with j hj
        linarith [(abs_le.mp (estimate j hj.1 hj.2.1 hj.2.2 ω)).2]
    have h := tendsto_integral_filter_of_dominated_convergence (fun ω => (D ω).toReal + 1)
      (ok.mono fun j hj => (mean j hj.2.1 hj.2.2).1.aestronglyMeasurable)
      (ok.mono fun j hj => bound j hj.1 hj.2.1 hj.2.2) (hi.add (integrable_const 1)) hz
    exact h.congr' (ok.mono fun j hj => (mean j hj.2.1 hj.2.2).2)
  · intro j hj hat hx'
    rw [← (mean j hat hx').2, ← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le (hi.add (integrable_const (1 : ℝ)))
      (bound j hj hat hx')).trans
    change (∫ ω, (D ω).toReal + 1 ∂P) ≤ (∫⁻ ω, D ω ∂P).toReal + 1
    rw [integral_add hi (integrable_const (1 : ℝ)), hmean, integral_const, probReal_univ, one_smul]

end

end Domains.Biology.CancerGenomics.DetectionDelay
