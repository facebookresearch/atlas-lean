/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.StaggeredAdoption
public import Mathlib.Probability.UniformOn

/-!
# Tests for staggered-adoption panel designs

A design with two periods and two equally likely units, one first treated in the second period
and one never treated, satisfies all the assumptions of `StaggeredAdoptionDesign`, so they are
not contradictory, and its no-anticipation and parallel-trends conditions are not vacuous: both
cohorts have positive probability. Its potential outcomes follow a common linear trend plus an
effect $1$ from the period of first treatment on, so the group-time average treatment effect of
the treated cohort is $1$ in the second period and $0$ in the first. The first and second periods
are the elements `0` and `1` of `Fin 2`.
-/

@[expose] public section

namespace DomainsTest.Economics.StaggeredAdoption

open MeasureTheory ProbabilityTheory Domains.Economics.StaggeredAdoption

/-- The units `true` and `false`, equally likely. -/
noncomputable def exMeasure : Measure Bool := uniformOn Set.univ

instance exMeasure_isProbabilityMeasure : IsProbabilityMeasure exMeasure := by
  unfold exMeasure
  infer_instance

/-- The unit `true` is treated in the second period; the unit `false` is never treated. -/
def exTreatment : Fin 2 → Bool → Bool := fun t ω => ω && decide (t = 1)

/-- The potential outcome in the period of index `t : Fin 2` when first treated in the period of
index `g`: the linear trend `t` plus `1` once `g ≤ t`. -/
noncomputable def exOutcome : Fin 2 → WithTop (Fin 2) → Bool → ℝ :=
  fun t g _ => ((t : ℕ) : ℝ) + if g ≤ t then 1 else 0

lemma exCohort_true : cohort exTreatment true = (1 : Fin 2) := by decide

lemma exCohort_false : cohort exTreatment false = ⊤ :=
  cohort_eq_top_iff.mpr fun t => by simp [exTreatment]

lemma exMeasure_pos {s : Set Bool} (h : s.Nonempty) : 0 < exMeasure s := by
  refine pos_iff_ne_zero.mpr fun h0 => ?_
  rw [exMeasure, uniformOn_eq_zero_iff Set.finite_univ, Set.univ_inter] at h0
  exact h.ne_empty h0

lemma exNeverTreated_pos : 0 < exMeasure (cohort exTreatment ⁻¹' {⊤}) :=
  exMeasure_pos ⟨false, exCohort_false⟩

/-- The two-unit design. -/
noncomputable def exDesign : StaggeredAdoptionDesign exMeasure 2 where
  two_le := le_rfl
  treatment := exTreatment
  measurable_treatment _ := measurable_of_countable _
  treatment_first ω := by cases ω <;> decide
  monotone_treatment ω a b hab := by
    fin_cases a <;> fin_cases b <;> cases ω <;> simp_all [exTreatment]
  potentialOutcome := exOutcome
  integrable_potentialOutcome _ _ := integrable_const _
  never_treated_pos := exNeverTreated_pos
  no_anticipation g t _ hlt := by
    have h1 : ¬((g : WithTop (Fin 2)) ≤ t) := not_le.mpr (WithTop.coe_lt_coe.mpr hlt)
    simp [exOutcome, h1]
  parallel_trends g s t hg _ _ := by
    have := cond_isProbabilityMeasure (μ := exMeasure) (ne_of_gt hg)
    have := cond_isProbabilityMeasure (μ := exMeasure) (ne_of_gt exNeverTreated_pos)
    simp only [exOutcome]
    rw [integral_const, integral_const, probReal_univ, probReal_univ]

/-- The support of the cohort is the second period and `∞`. -/
example : cohortSupport exMeasure exTreatment = {((1 : Fin 2) : WithTop (Fin 2)), ⊤} := by
  ext g
  constructor
  · intro hg
    by_contra hne
    have hempty : cohort exTreatment ⁻¹' {g} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hne ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      cases ω
      · rw [exCohort_false] at hω
        exact Or.inr hω.symm
      · rw [exCohort_true] at hω
        exact Or.inl hω.symm
    simp [cohortSupport, hempty] at hg
  · rintro (rfl | rfl)
    · exact exMeasure_pos ⟨true, exCohort_true⟩
    · exact exNeverTreated_pos

/-- The treated unit's observed outcome in the second period is its treated potential outcome. -/
example : exDesign.observedOutcome 1 true = 2 := by
  rw [exDesign.observedOutcome_of_cohort_eq exCohort_true]
  norm_num [exDesign, exOutcome]

/-- The never-treated unit's observed outcome in the second period is the trend alone. -/
example : exDesign.observedOutcome 1 false = 1 := by
  rw [exDesign.observedOutcome_of_cohort_eq exCohort_false]
  norm_num [exDesign, exOutcome]

/-- The treated cohort's effect in its adoption period is `1`. -/
example : exDesign.groupTimeATT 1 1 = 1 := by
  have := cond_isProbabilityMeasure (μ := exMeasure) (ne_of_gt
    (exMeasure_pos (s := cohort exTreatment ⁻¹' {((1 : Fin 2) : WithTop (Fin 2))})
      ⟨true, exCohort_true⟩))
  simp only [StaggeredAdoptionDesign.groupTimeATT, MathlibExt.Probability.Causality.att, exDesign,
    exOutcome]
  rw [integral_const, probReal_univ]
  norm_num

/-- The treated cohort's effect before its adoption is `0`. -/
example : exDesign.groupTimeATT 1 0 = 0 :=
  exDesign.groupTimeATT_eq_zero_of_lt (by decide)

/-- In every design, the cohort of a unit is never the first period. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℕ}
    (P : StaggeredAdoptionDesign μ T) (ω : Ω) (g : Fin T) (h : cohort P.treatment ω = g) :
    (g : ℕ) ≠ 0 :=
  (P.pos_of_cohort_eq h).ne'

/-- In every design, a unit is treated in a period exactly when its cohort is no later. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℕ}
    (P : StaggeredAdoptionDesign μ T) (ω : Ω) (t : Fin T) :
    P.treatment t ω = true ↔ cohort P.treatment ω ≤ t :=
  treatment_eq_true_iff_cohort_le (P.monotone_treatment ω) t

/-- In every design, a unit's cohort is `∞` exactly when it is treated in no period. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℕ}
    (P : StaggeredAdoptionDesign μ T) (ω : Ω) :
    cohort P.treatment ω = ⊤ ↔ ∀ t, P.treatment t ω = false :=
  cohort_eq_top_iff

/-- In every design, the cohort is a random variable: each event `{G ∈ s}` is measurable. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℕ}
    (P : StaggeredAdoptionDesign μ T) (s : Set (WithTop (Fin T))) :
    MeasurableSet (cohort P.treatment ⁻¹' s) :=
  measurableSet_cohort_preimage P.measurable_treatment s

/-- In every design, almost every unit's cohort has positive probability. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℕ}
    (P : StaggeredAdoptionDesign μ T) :
    ∀ᵐ ω ∂μ, 0 < μ (cohort P.treatment ⁻¹' {cohort P.treatment ω}) :=
  ae_cohort_mem_cohortSupport μ P.treatment

end DomainsTest.Economics.StaggeredAdoption
