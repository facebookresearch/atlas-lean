/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Extension
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Compactness on sampled paths

A violation of the modulus at sampled times is open in the product topology. The lower
bound for probabilities of open sets therefore transfers the oscillation estimate, without
putting a topology on the full trajectory space.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

/-- Sample the trajectory at nonnegative dyadic times. -/
@[expose] public def sample {Ω : Type*} (X : ℝ → Ω → State) (ω : Ω) : Samples :=
  fun i => X (sampleTime i) ω

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → ProbabilityMeasure (Ω k)}
    {X : (k : ℕ) → ℝ → Ω k → State} {Q : ProbabilityMeasure Samples}

/-- Measurable time slices, vanishing oscillation probabilities on bounded horizons, and
weak convergence of the sampled laws to `Q`. -/
public structure GridLimit (P : (k : ℕ) → ProbabilityMeasure (Ω k))
    (X : (k : ℕ) → ℝ → Ω k → State) (Q : ProbabilityMeasure Samples) : Prop where
  /-- Every time slice of the original processes is measurable. -/
  measurable : ∀ k t, Measurable (X k t)
  /-- On each integer horizon the oscillations are small in probability on the sequence tail. -/
  modulus : ∀ L : ℕ, ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ > 0,
    ∀ᶠ k in atTop, (P k : Measure (Ω k)).real (oscillation (X k) L δ ε) ≤ η
  /-- Weak convergence in the countable product of state spaces. -/
  tendsto : Tendsto (fun k => (P k).map (sample (X k))) atTop (𝓝 Q)

variable (h : GridLimit P X Q)

include h in
/-- For a grid limit the sampled original trajectory is measurable at every index. -/
public theorem GridLimit.measurable_sample (k : ℕ) : Measurable (sample (X k)) :=
  Measurable.of_eval fun i => h.measurable k (sampleTime i)

private def violation (L : ℕ) (δ ε : ℝ) := {x : Samples | ∃ i j,
  sampleTime i ≤ L ∧ sampleTime j ≤ L ∧ dist (sampleTime i) (sampleTime j) < δ ∧
  ε < dist (x i) (x j)}

private lemma violation_open (L : ℕ) (δ ε : ℝ) : IsOpen (violation L δ ε) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨i, j, hi, hj, hd, hx⟩
  have hc : Continuous (fun y : Samples => dist (y i) (y j)) :=
    (continuous_apply i).dist (continuous_apply j)
  filter_upwards [(hc.tendsto x).eventually (lt_mem_nhds hx)] with y hy
  exact ⟨i, j, hi, hj, hd, hy⟩

include h in
private lemma violation_small (L : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, (Q : Measure Samples).real (violation L δ ε) ≤ η := by
  obtain ⟨δ, hd, hδ⟩ := h.modulus L ε η hε hη
  refine ⟨δ, hd, ?_⟩
  have ho := violation_open L δ ε
  have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto ho
  have hb : (Q : Measure Samples) (violation L δ ε) ≤ ENNReal.ofReal η := by
    refine hp.trans (liminf_le_of_le (by isBoundedDefault) ?_)
    intro b hB
    obtain ⟨k, hk, hk'⟩ := (hδ.and hB).exists
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (h.measurable_sample k)
      ho.measurableSet] at hk'
    have hsub : sample (X k) ⁻¹' violation L δ ε ⊆ oscillation (X k) L δ ε := by
      rintro ω ⟨i, j, hi, hj, hdist, he⟩
      exact ⟨_, ⟨sampleTime_nonneg i, hi⟩, _, ⟨sampleTime_nonneg j, hj⟩, hdist, he⟩
    refine (hk'.trans (measure_mono hsub)).trans ?_
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal hk
  simpa only [measureReal_def, ENNReal.toReal_ofReal hη.le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hb

include h in
private lemma ae_scale (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(Q : Measure Samples), ∃ δ > 0, x ∉ violation L δ ε := by
  rw [ae_iff, ← measureReal_eq_zero_iff (measure_ne_top _ _)]
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun η hη => ?_) measureReal_nonneg
  obtain ⟨δ, hd, hδ⟩ := violation_small h L hε hη
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hδ
  exact fun x hx => by_contra fun hn => hx ⟨δ, hd, hn⟩

include h in
/-- Almost every sample under a grid limit extends to a continuous path, with a measurable
choice of realization which agrees simultaneously at all sampled times. -/
public theorem GridLimit.realization : ∃ R : Samples → CPath, Measurable R ∧
    ∀ᵐ x ∂(Q : Measure Samples), ∀ i, R x (sampleTime i).toNNReal = x i := by
  apply realize_samples
  have hall : ∀ᵐ x ∂(Q : Measure Samples), ∀ L j : ℕ,
      ∃ δ > 0, x ∉ violation L δ (1 / (j + 1 : ℝ)) :=
    ae_all_iff.mpr fun L => ae_all_iff.mpr fun j => ae_scale h L (by positivity)
  filter_upwards [hall] with x hx L ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨δ, hδ, hn⟩ := hx L j
  refine ⟨δ, hδ, fun i k hi hk hd => lt_of_le_of_lt (le_of_not_gt ?_) hj⟩
  exact fun hg => hn ⟨i, k, hi, hk, hd, hg⟩

end Domains.Biology.PopulationGenetics.TwoScaleSelection
