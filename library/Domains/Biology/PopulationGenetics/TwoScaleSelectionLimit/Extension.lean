/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Cells
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Continuous extension from countably many samples

A sample records a value for each numerator and dyadic level. Uniform continuity on bounded
time intervals forces repeated representations of a time to agree. Left roundings then
converge to the unique prescribed values, and give measurable coordinates for the extension.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

/-- State samples indexed by a natural numerator and a dyadic level. -/
public abbrev Samples := ℕ × ℕ → State

/-- Nonnegative real time represented by numerator `i.1` at level `i.2`. -/
@[expose] public def sampleTime (i : ℕ × ℕ) : ℝ := (i.1 : ℝ) / 2 ^ i.2

/-- The time indexed by any pair of naturals is nonnegative. -/
public lemma sampleTime_nonneg (i : ℕ × ℕ) : 0 ≤ sampleTime i := by
  unfold sampleTime
  positivity

/-- Local uniform continuity of the samples, including agreement at repeated times. -/
@[expose] public def RegularSample (x : Samples) : Prop :=
  ∀ L : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ i j, sampleTime i ≤ L → sampleTime j ≤ L →
    dist (sampleTime i) (sampleTime j) < δ → dist (x i) (x j) < ε

private def leftIndex (t : ℝ≥0) (k : ℕ) := (⌊(t : ℝ) * 2 ^ k⌋₊, k)

private lemma left_limit (t : ℝ≥0) :
    Tendsto (fun k => sampleTime (leftIndex t k)) atTop (𝓝 (t : ℝ)) := by
  exact (tendsto_nat_floor_mul_div_atTop t.property).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))

private lemma along_cauchy {x : Samples} (hx : RegularSample x) (t : ℝ≥0) :
    CauchySeq (fun k => x (leftIndex t k)) := by
  obtain ⟨L, hL⟩ := exists_nat_gt (t : ℝ)
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := hx L ε hε
  obtain ⟨N, hn⟩ := eventually_atTop.mp (((left_limit t).eventually_lt_const hL).and
    (Metric.tendsto_nhds.mp (left_limit t) (δ / 2) (half_pos hδ)))
  refine ⟨N, fun i hi j hj => hd _ _ (hn i hi).1.le (hn j hj).1.le ?_⟩
  exact (dist_triangle_right _ _ (t : ℝ)).trans_lt
    ((add_lt_add (hn i hi).2 (hn j hj).2).trans_eq (add_halves δ))

private lemma path_exists {x : Samples} (hx : RegularSample x) :
    ∃ p : CPath, ∀ i, p (sampleTime i).toNNReal = x i := by
  choose p hp using fun t => cauchySeq_tendsto_of_complete (along_cauchy hx t)
  have hc : Continuous p := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨L, hL⟩ := exists_nat_gt ((t : ℝ) + 1)
    refine Metric.continuousAt_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hd⟩ := hx L (ε / 2) (half_pos hε)
    refine ⟨min 1 δ, lt_min one_pos hδ, fun s hs => ?_⟩
    rw [NNReal.dist_eq, ← Real.dist_eq, lt_min_iff] at hs
    have hsL : (s : ℝ) < L := by
      have h := hs.1
      rw [Real.dist_eq, abs_lt] at h
      linarith
    have htL : (t : ℝ) < L := by linarith
    refine lt_of_le_of_lt (le_of_tendsto ((hp s).dist (hp t)) ?_) (half_lt_self hε)
    filter_upwards [(left_limit s).eventually_lt_const hsL,
      (left_limit t).eventually_lt_const htL,
      ((left_limit s).dist (left_limit t)).eventually_lt_const hs.2] with k h₁ h₂ h₃
    exact (hd _ _ h₁.le h₂.le h₃).le
  refine ⟨⟨p, hc⟩, fun i => ?_⟩
  apply tendsto_nhds_unique (hp (sampleTime i).toNNReal)
  have ht := left_limit (sampleTime i).toNNReal
  rw [Real.coe_toNNReal _ (sampleTime_nonneg i)] at ht
  obtain ⟨L, hL⟩ := exists_nat_gt (sampleTime i)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := hx L ε hε
  filter_upwards [ht.eventually_lt_const hL, Metric.tendsto_nhds.mp ht δ hδ] with k hk hk'
  exact hd _ _ hk.le hL.le hk'

/-- If a sample law almost surely satisfies the local modulus criterion, it admits a
measurable continuous-path realization agreeing almost surely at every sample time. -/
public theorem realize_samples {Q : ProbabilityMeasure Samples}
    (hq : ∀ᵐ x ∂(Q : Measure Samples), RegularSample x) :
    ∃ R : Samples → CPath, Measurable R ∧
      ∀ᵐ x ∂(Q : Measure Samples), ∀ i, R x (sampleTime i).toNNReal = x i := by
  classical
  obtain ⟨B, hsub, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hq)
  have hgood (x : Samples) (hx : x ∉ B) : RegularSample x := by
    by_contra h
    exact hx (hsub h)
  let p₀ : CPath := ContinuousMap.const _ (LevyProkhorov.ofMeasure
    (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure unitInterval))
  let R : Samples → CPath := fun x => if h : x ∉ B then (path_exists (hgood x h)).choose else p₀
  have he (x) (hx : x ∉ B) (i) : R x (sampleTime i).toNNReal = x i := by
    simp only [R, dite_eq_left hx]
    exact (path_exists (hgood x hx)).choose_spec i
  refine ⟨R, ContinuousMap.measurable_iff_eval.mpr fun t => ?_, ?_⟩
  · let F := fun (k : ℕ) (x : Samples) => if x ∈ B then p₀ t else x (leftIndex t k)
    refine measurable_of_tendsto_metrizable (f := F) (fun k =>
      Measurable.ite hm measurable_const (measurable_pi_apply _)) (tendsto_pi_nhds.mpr ?_)
    intro x
    by_cases hx : x ∈ B
    · have hx' : ¬ x ∉ B := not_not.mpr hx
      simp only [F, ite_eq_left hx, R, dite_eq_right hx']
      exact tendsto_const_nhds
    · have hlim := (R x).continuous.continuousAt.tendsto.comp (tendsto_real_toNNReal (left_limit t))
      simpa only [Function.comp_def, he x hx, Real.toNNReal_coe, F, ite_eq_right hx] using hlim
  · exact (ae_iff.mpr (show (Q : Measure Samples) {x | ¬ x ∉ B} = 0 by simpa using hz) :
      ∀ᵐ x ∂(Q : Measure Samples), x ∉ B).mono he

end Domains.Biology.PopulationGenetics.TwoScaleSelection
