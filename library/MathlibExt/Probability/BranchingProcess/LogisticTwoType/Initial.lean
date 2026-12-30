/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Extension

/-!
# Initial law of the localized process and its limits

The ratio defining frequency need not be continuous where both densities vanish.
Replace the denominator by the maximum of the total density and one half. The resulting
continuous map agrees with the frequency inside the localization tube and on the line
of unit total density.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching.Regime

noncomputable section

variable (R : Regime)

private def ratio (x : ℝ × ℝ) := x.2 / max (1 / 2) (x.1 + x.2)

private lemma ratio_initial :
    TendstoInDistribution
      (fun (K : ℕ) (ω : Sample (ℕ × ℕ)) => ratio (densities K ω.1))
      atTop id R.inputs R.ρ := by
  have hc : Continuous ratio := continuous_snd.div
    (continuous_const.max (continuous_fst.add continuous_snd)) fun x =>
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)).ne'
  have h := R.initial.continuous_comp hc
  have he : ratio ∘ (fun w : ℝ => (1 - w, w)) = id := by
    funext w
    norm_num [Function.comp_def, ratio]
  rw [he] at h
  refine ⟨fun K => (Measurable.of_discrete (f := ratio ∘ densities K)).comp
    measurable_fst |>.aemeasurable, h.aemeasurable_limit, ?_⟩
  have hmap (K) : (R.inputs K).map (fun ω => ratio (densities K ω.1)) =
      (R.ν K).map (ratio ∘ densities K) := by
    rw [← law_map_fst (R.rates K) (R.ν K), Measure.map_map Measurable.of_discrete measurable_fst]
    rfl
  simpa only [hmap] using h.tendsto

/-- The initial localized frequencies converge in distribution to the identity under
the prescribed probability law `ρ`. -/
theorem initial_localized :
    TendstoInDistribution (fun K => R.localized K 0) atTop id R.inputs R.ρ := by
  refine distribution_of_approximations (fun K => (R.measurable_localized K 0).aemeasurable)
    measurable_id.aemeasurable _ _ (fun _ => R.ratio_initial)
    (.of_forall fun _ => tendsto_const_nhds) fun δ ε hδ hε => .of_forall fun _ => ?_
  filter_upwards [(R.tendsto_stoppedBy 0).eventually (gt_mem_nhds hε),
    eventually_gt_atTop 0] with K hk hK
  refine ⟨_, R.measurableSet_stoppedBy _ _, le_of_lt hk, ?_⟩
  filter_upwards [R.localized_zero hK] with ω hω
  intro he
  have ha : ω.1 ∈ tube K (R.radius K) :=
    Classical.byContradiction fun hn => he (.inl ⟨0, (arrival_zero ..).le, hn⟩)
  have ht := (abs_lt.mp
    (show |(densities K ω.1).1 + (densities K ω.1).2 - 1| < R.radius K from ha)).1
  have h : 1 / 2 ≤ (densities K ω.1).1 + (densities K ω.1).2 := by
    linarith [R.radius_le K]
  rw [hω, ← frequency_densities hK, ratio, max_eq_right h, frequency, edist_self]
  exact bot_le

/-- Every finite observation limit along capacities tending to infinity has initial law
`ρ`. -/
theorem FiniteConvergence.initial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} {R : Regime} {k : ℕ → ℕ}
    (h : R.FiniteConvergence k P W) (hk : Tendsto k atTop atTop) : P.map (W 0) = R.ρ := by
  have hw : TendstoInDistribution (fun j => R.localized (k j) 0) atTop (W 0)
      (fun j => R.inputs (k j)) P :=
    (h (fun _ : Unit => 0)).continuous_comp (continuous_apply ())
  have hv : TendstoInDistribution (fun j => R.localized (k j) 0) atTop id
      (fun j => R.inputs (k j)) R.ρ :=
    ⟨fun _ => R.initial_localized.forall_aemeasurable _, measurable_id.aemeasurable,
      R.initial_localized.tendsto.comp hk⟩
  exact (tendstoInDistribution_unique _ hw hv).trans Measure.map_id

end

end MathlibExt.Probability.LogisticBranching.Regime
