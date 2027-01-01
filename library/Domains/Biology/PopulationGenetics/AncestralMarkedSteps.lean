/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.AncestralJumpRates

/-!
# Labelled jumps of the killed ancestral graph
-/

@[expose] public section

namespace WantedExt.Biology.KilledAncestralSelectionGraphWanted

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open WantedExt.Biology.MoranGraphicalRepresentationWanted (Channel)

noncomputable section

variable (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0)

/-- A mark names a channel among the current lines, indexed anew after each event.
An idle mark keeps the state fixed and only pads a stream with no possible exit. -/
inductive Mark
  | event (k : ℕ) (e : Channel k)
  | idle (x : State)

instance instMeasurableSpaceMark : MeasurableSpace Mark := ⊤

/-- The new line count determined by the label. -/
def Mark.target : Mark → State
  | .event k e => ancestralTarget k e
  | .idle x => x

/-- At any count use the total rate of the channels with the given nonnegative parameters.
Use rate one for padding at zero total rate and in the cemetery. -/
def clockRate : State → ℝ
  | none => 1
  | some k => if totalRate σ ϑ ν k = 0 then 1 else totalRate σ ϑ ν k

lemma clockRate_pos (x : State) : 0 < clockRate σ ϑ ν x := by
  cases x with
  | none => simp [clockRate]
  | some k =>
    rw [clockRate]
    split
    · exact one_pos
    · exact_mod_cast pos_of_ne_zero (by assumption : totalRate σ ϑ ν k ≠ 0)

/-- For nonnegative rates and mutation weights, choose each channel with probability
equal to its rate divided by the positive total rate. At zero total rate or in the
cemetery, choose the idle mark of the current state with probability one. -/
def markLaw : State → Measure Mark
  | none => Measure.dirac (.idle none)
  | some k =>
    if totalRate σ ϑ ν k = 0 then Measure.dirac (.idle (some k)) else
      ∑ e : Channel k,
        ((ancestralChannelRate σ ϑ ν k e : ℝ≥0∞) / totalRate σ ϑ ν k) •
          Measure.dirac (.event k e)

instance instProbabilityMarkLaw (x : State) : IsProbabilityMeasure (markLaw σ ϑ ν x) := by
  cases x with
  | none => rw [markLaw]; infer_instance
  | some k =>
    rw [markLaw]
    split
    · infer_instance
    · rename_i h
      constructor
      simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      simp_rw [← ENNReal.coe_div h]
      rw [← ENNReal.ofNNReal_finsetSum, ← Finset.sum_div]
      change ((totalRate σ ϑ ν k / totalRate σ ϑ ν k : ℝ≥0) : ℝ≥0∞) = 1
      rw [div_self h, ENNReal.coe_one]

/-- At any count `k` with positive total rate, the mass of each channel `e` is its
nonnegative rate divided by that total, even when other channels have the same target. -/
theorem markLaw_event {k : ℕ} (h : totalRate σ ϑ ν k ≠ 0) (e : Channel k) :
    markLaw σ ϑ ν (some k) {Mark.event k e} =
      (ancestralChannelRate σ ϑ ν k e : ℝ≥0∞) / totalRate σ ϑ ν k := by
  classical
  rw [markLaw, ite_eq_right h, sum_apply, Finset.sum_eq_single e]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

/-- At any state, pair an exponential duration of rate `clockRate` with an independent
label of law `markLaw`, using the same nonnegative parameters for both. -/
def markedStep (x : State) : Measure (ℝ × Mark) :=
  (expMeasure (clockRate σ ϑ ν x)).prod (markLaw σ ϑ ν x)

instance instProbabilityMarkedStep (x : State) :
    IsProbabilityMeasure (markedStep σ ϑ ν x) := by
  have := isProbabilityMeasure_expMeasure (clockRate_pos σ ϑ ν x)
  unfold markedStep
  infer_instance

/-- At count `k` with positive total rate, the mass of any time set `s` paired with one
channel `e` is its exponential mass times the probability in `markLaw_event`. -/
theorem markedStep_event {k : ℕ} (h : totalRate σ ϑ ν k ≠ 0)
    (e : Channel k) (s : Set ℝ) :
    markedStep σ ϑ ν (some k) (s ×ˢ {Mark.event k e}) =
      expMeasure (totalRate σ ϑ ν k) s *
        ((ancestralChannelRate σ ϑ ν k e : ℝ≥0∞) / totalRate σ ϑ ν k) := by
  rw [markedStep, Measure.prod_prod, markLaw_event σ ϑ ν h, clockRate, ite_eq_right h]

/-- For any state and nonnegative parameters, mapping labels to targets gives `stepLaw`.
The masses of all channels sharing a target add, including both pruning and coalescence. -/
theorem map_markedStep (x : State) :
    (markedStep σ ϑ ν x).map (Prod.map id Mark.target) = stepLaw σ ϑ ν x := by
  have measurable_target : Measurable Mark.target := Measurable.of_discrete
  rw [markedStep, ← Measure.map_prod_map _ _ measurable_id measurable_target, Measure.map_id]
  cases x with
  | none => simp [markLaw, clockRate, stepLaw, Mark.target]
  | some k =>
    rw [clockRate, markLaw, stepLaw]
    split
    · simp [Mark.target]
    · congr 1
      ext s hs
      rw [Measure.map_apply measurable_target hs, sum_apply,
        sum_apply]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : ancestralTarget k e ∈ s
      · have hm : Mark.event k e ∈ Mark.target ⁻¹' s := he
        simp [he, hm]
      · have hm : Mark.event k e ∉ Mark.target ⁻¹' s := he
        simp [he, hm]

/-- At every state the duration under `markedStep` is almost surely positive, including
for idle steps and any nonnegative rate and mutation parameters. -/
lemma positive_duration (x : State) :
    ∀ᵐ z ∂markedStep σ ϑ ν x, 0 < z.1 := by
  have hp : ∀ᵐ t ∂expMeasure (clockRate σ ϑ ν x), 0 < t := by
    change ∀ᵐ t ∂volume.withDensity (exponentialPDF (clockRate σ ϑ ν x)), 0 < t
    have hm : Measurable (exponentialPDF (clockRate σ ϑ ν x)) :=
      (measurable_exponentialPDFReal _).ennreal_ofReal
    rw [ae_withDensity_iff hm]
    have hzero : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
    filter_upwards [hzero] with t ht hd
    exact lt_of_le_of_ne (le_of_not_gt fun hn => hd (exponentialPDF_of_neg hn)) ht.symm
  exact Measure.quasiMeasurePreserving_fst.ae hp

end
end WantedExt.Biology.KilledAncestralSelectionGraphWanted
