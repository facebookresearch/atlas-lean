/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Polynomial
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-!
# Uniqueness of finite-dimensional distributions

For two realizations of a regime, use products of bounded continuous tests to
adjoin a later observation to a vector on which the laws agree. Starting at time
zero and adjoining times in increasing order gives equality of all finite laws.
Consequently every subsequence limit constructed from the localized processes
has the same finite laws as any given solution with the prescribed initial law.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching.Realization

noncomputable section

universe u v

variable {R : Regime} {X : Realization.{u} R} {Y : Realization.{v} R}

private lemma pair_eq {ι : Type} [Finite ι] {r : ι → ℝ≥0}
    (h : X.P.map (X.vector r) = Y.P.map (Y.vector r))
    (i : ι) (hr : ∀ j, r j ≤ r i) {t : ℝ≥0} (ht : r i ≤ t) :
    X.P.map (fun ω => (X.vector r ω, X.W t ω)) =
      Y.P.map (fun ω => (Y.vector r ω, Y.W t ω)) := by
  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro G f
  have hg : Continuous (fun p : (ι → ℝ) × ℝ => G p.1 * f p.2) :=
    (G.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)
  rw [integral_map ((X.measurable_vector r).prodMk (X.measurable t)).aemeasurable
      hg.aestronglyMeasurable,
    integral_map ((Y.measurable_vector r).prodMk (Y.measurable t)).aemeasurable
      hg.aestronglyMeasurable]
  have he := weighted_eq G h i hr ht f.continuous
  unfold weighted at he
  rw [Real.toNNReal_coe] at he
  exact he

variable (X Y)

private lemma vector_set (I : Finset ℝ≥0) :
    X.P.map (X.vector (fun j : ↥(insert (0 : ℝ≥0) I) => j.val)) =
      Y.P.map (Y.vector (fun j : ↥(insert (0 : ℝ≥0) I) => j.val)) := by
  induction I using Finset.induction_on_max with
  | empty =>
    let p (w : ℝ) (_ : ↥(insert (0 : ℝ≥0) (∅ : Finset ℝ≥0))) := w
    have hp : Measurable p := measurable_pi_iff.mpr fun _ => measurable_id
    have he := congrArg (Measure.map p) (X.initial.trans Y.initial.symm)
    rw [Measure.map_map hp (X.measurable _), Measure.map_map hp (Y.measurable _)] at he
    convert he using 2 <;> funext ω j
    all_goals
      have hj : j.val = 0 := by simpa using j.property
      simp [vector, hj, p]
  | insert t I ht ih =>
    let S := insert (0 : ℝ≥0) I
    let r (j : S) := j.val
    have hs : S.Nonempty := ⟨0, Finset.mem_insert_self ..⟩
    let i : S := ⟨S.max' hs, S.max'_mem hs⟩
    have hr : ∀ j, r j ≤ r i := fun j => S.le_max' _ j.property
    have hit : r i ≤ t := by
      rcases Finset.mem_insert.mp i.property with h | h
      · exact h.le.trans zero_le
      · exact (ht _ h).le
    let p (z : (S → ℝ) × ℝ) (j : ↥(insert (0 : ℝ≥0) (insert t I))) :=
      if h : j.val ∈ S then z.1 ⟨j.val, h⟩ else z.2
    have hp : Measurable p := by
      refine measurable_pi_iff.mpr fun j => ?_
      by_cases h : j.val ∈ S
      · simp only [p, dite_eq_left h]
        exact (measurable_pi_apply _).comp measurable_fst
      · simp only [p, dite_eq_right h]
        exact measurable_snd
    have he := congrArg (Measure.map p) (pair_eq ih i hr hit)
    rw [Measure.map_map hp ((X.measurable_vector r).prodMk (X.measurable t)),
      Measure.map_map hp ((Y.measurable_vector r).prodMk (Y.measurable t))] at he
    convert he using 2 <;> funext ω j
    all_goals
      dsimp only [Function.comp_apply, p]
      split
      · rfl
      · rename_i h
        have hj : j.val = t := by
          have hh := j.property
          simp only [S, Finset.mem_insert] at h hh
          tauto
        simp [vector, hj]

/-- Two solutions with the parameters and initial law of the same regime have equal
laws at any finite family of times, including repetitions, across universes. -/
theorem vector_eq {ι : Type} [Finite ι] (r : ι → ℝ≥0) :
    X.P.map (X.vector r) = Y.P.map (Y.vector r) := by
  let := Fintype.ofFinite ι
  let I := Finset.univ.image r
  let p (z : ↥(insert (0 : ℝ≥0) I) → ℝ) (i : ι) :=
    z ⟨r i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem r (Finset.mem_univ i))⟩
  have hp : Measurable p := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have he := congrArg (Measure.map p) (vector_set X Y I)
  rw [Measure.map_map hp (X.measurable_vector _), Measure.map_map hp (Y.measurable_vector _)] at he
  exact he

/-- The finite observations of the localized processes converge in law to those
of any realization of the regime. -/
theorem finiteConvergence : R.FiniteConvergence id Y.P Y.W := by
  intro ι _ r
  refine ⟨fun k => (measurable_pi_iff.mpr fun i => R.measurable_localized k (r i)).aemeasurable,
    (Y.measurable_vector r).aemeasurable, tendsto_of_subseq_tendsto ?_⟩
  intro k hk
  obtain ⟨l, Ω, m, P, prob, ℱ, W, _, hs, hρ, hconv⟩ := R.subsequence_solution hk
  let Z : Realization.{0} R := { Ω := Ω, P := P, ℱ := ℱ, W := W, solution := hs, initial := hρ }
  refine ⟨l, ?_⟩
  have hm := (Z.measurable_vector r).aemeasurable (μ := Z.P)
  have hy := (Y.measurable_vector r).aemeasurable (μ := Y.P)
  have he : (⟨Z.P.map (Z.vector r), inferInstance⟩ : ProbabilityMeasure (ι → ℝ)) =
      ⟨Y.P.map (Y.vector r), inferInstance⟩ := Subtype.ext (Z.vector_eq Y r)
  change Tendsto (β := ProbabilityMeasure (ι → ℝ)) _ _ (𝓝 ⟨Y.P.map (Y.vector r), inferInstance⟩)
  rw [← he]
  exact (hconv r).tendsto

end

end MathlibExt.Probability.LogisticBranching.Realization
