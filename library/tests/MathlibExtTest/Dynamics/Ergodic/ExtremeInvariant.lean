/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Ergodic.ExtremeInvariant
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic

/-! Tests for extreme invariant measures and the Bauer maximum principle. Dirac masses at common
fixed points are extreme; the fair mixture of the two Dirac masses on `Bool` is invariant but not
extreme, since it splits the invariant set `{true}`. On `ℝ`, the Bauer maximum principle applied
to `δ₀`, `δ₁` and their fair mixture, with a function that is `0` at `0` and `1` at `1`, shows
that `δ₁` is an extreme point of these three measures. The (invariant) probability measures
carried by `[0, 1]` form compact sets, and extreme invariant maximizers exist for the halving map
`x ↦ x / 2`. -/

open MeasureTheory Set
open scoped ENNReal BoundedContinuousFunction

namespace MathlibExtTest.Dynamics.Ergodic.ExtremeInvariant

open MathlibExt.Dynamics.Ergodic

/-- The trivial family of maps on `Bool`. -/
def idFam : Unit → Bool → Bool := fun _ => id

/-- The Dirac mass at `true` is invariant under the identity. -/
example : Measure.dirac true ∈ invariantProbabilityMeasures idFam :=
  ⟨fun _ => MeasurePreserving.id _, inferInstance⟩

/-- Dirac masses at common fixed points are extreme invariant measures. -/
example : IsExtremeInvariant idFam (Measure.dirac true) :=
  isExtremeInvariant_dirac (fun _ => measurable_id) fun _ => rfl

/-- The fair mixture of the two Dirac masses on `Bool`. -/
noncomputable def half : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

theorem half_true : half {true} = 2⁻¹ := by
  simp [half]

instance : IsProbabilityMeasure half :=
  ⟨by simp [half, ENNReal.inv_two_add_inv_two]⟩

/-- The fair mixture is an invariant probability measure of the identity. -/
example : half ∈ invariantProbabilityMeasures idFam :=
  ⟨fun _ => MeasurePreserving.id _, inferInstance⟩

/-- The fair mixture is not extreme: it gives the invariant set `{true}` measure `1 / 2`. -/
example : ¬ IsExtremeInvariant idFam half := by
  intro h
  rcases h.measure_eq_zero_or_one (measurableSet_singleton true) (fun _ => rfl) with h0 | h1
  · rw [half_true] at h0
    simp at h0
  · rw [half_true] at h1
    have : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 (by norm_num)
    exact this.ne h1

/-- The Dirac mass at `true` is an invariant probability measure carried by `{true}`. -/
example : Measure.dirac true ∈ {ν ∈ invariantProbabilityMeasures idFam | ν {true} = 1} :=
  ⟨⟨fun _ => MeasurePreserving.id _, inferInstance⟩, by simp⟩

/-! ### The Bauer maximum principle on three measures on `ℝ` -/

/-- The fair mixture of `δ₀` and `δ₁` on `ℝ`. -/
noncomputable def mix : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

instance : IsProbabilityMeasure mix :=
  ⟨by simp [mix, ENNReal.inv_two_add_inv_two]⟩

/-- The three measures `δ₀`, `δ₁` and their fair mixture. -/
noncomputable def three : Set (Measure ℝ) := {Measure.dirac 0, Measure.dirac 1, mix}

/-- The bounded continuous function `x ↦ max 0 (min x 1)`. -/
noncomputable def clamp : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max 0 (min x 1)) (by fun_prop) 1
    fun x => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> cases le_total x 1 <;> simp_all [max_def] <;> split_ifs <;> linarith

theorem integral_clamp_dirac (a : ℝ) : ∫ x, clamp x ∂(Measure.dirac a) = max 0 (min a 1) := by
  rw [integral_dirac]
  rfl

theorem integral_clamp_mix : ∫ x, clamp x ∂mix = 2⁻¹ := by
  have hi : ∀ a : ℝ, Integrable (fun x => clamp x) (Measure.dirac a) := fun a =>
    clamp.integrable _
  rw [show mix = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1) from rfl,
    integral_smul_measure, integral_add_measure (hi 0) (hi 1), integral_clamp_dirac,
    integral_clamp_dirac]
  norm_num

/-- By the Bauer maximum principle, `δ₁`, the only one of the three measures at which the integral
of `clamp` is `1`, is an extreme point of the three. -/
example : Measure.dirac (1 : ℝ) ∈ three.extremePoints ℝ≥0∞ := by
  have hprob : ∀ ν ∈ three, IsProbabilityMeasure ν := by
    rintro ν (rfl | rfl | rfl) <;> infer_instance
  have hcomp : IsCompact {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ∈ three} :=
    ((((Set.finite_singleton mix).insert (Measure.dirac 1)).insert (Measure.dirac 0)).preimage
      ProbabilityMeasure.toMeasure_injective.injOn).isCompact
  obtain ⟨μ, hμ, hmax⟩ :=
    exists_mem_extremePoints_forall_integral_le hprob hcomp ⟨_, Or.inl rfl⟩ clamp
  have h1 := hmax (Measure.dirac 1) (Or.inr (Or.inl rfl))
  rw [integral_clamp_dirac] at h1
  rcases extremePoints_subset hμ with rfl | rfl | rfl
  · rw [integral_clamp_dirac] at h1
    norm_num at h1
  · exact hμ
  · rw [integral_clamp_mix] at h1
    norm_num at h1

/-! ### Compactness and extreme invariant maximizers on `ℝ` -/

/-- The probability measures on `ℝ` carried by `[0, 1]` form a compact set. -/
example : IsCompact {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) (Icc 0 1) = 1} :=
  isCompact_setOf_measure_eq_one isCompact_Icc

/-- The halving map `x ↦ x / 2` of `ℝ`, as a family indexed by `Unit`. -/
noncomputable def halve : Unit → ℝ → ℝ := fun _ x => x / 2

theorem continuous_halve (t : Unit) : Continuous (halve t) :=
  continuous_id.div_const 2

/-- The invariant probability measures of the halving map carried by `[0, 1]` form a compact
set. -/
example : IsCompact {ν : ProbabilityMeasure ℝ |
    (ν : Measure ℝ) ∈ invariantProbabilityMeasures halve ∧ (ν : Measure ℝ) (Icc 0 1) = 1} :=
  isCompact_setOf_invariant_measure_eq_one continuous_halve isCompact_Icc

/-- `δ₀` is an invariant probability measure of the halving map carried by `[0, 1]`, so some
extreme invariant measure carried by `[0, 1]` maximizes the integral of `clamp` among them. -/
example : ∃ μ, IsExtremeInvariant halve μ ∧ μ (Icc 0 1) = 1 ∧
    ∀ ν ∈ invariantProbabilityMeasures halve, ν (Icc 0 1) = 1 →
      ∫ x, clamp x ∂ν ≤ ∫ x, clamp x ∂μ :=
  exists_isExtremeInvariant_forall_integral_le continuous_halve isCompact_Icc
    (η := Measure.dirac 0) ⟨fun t => ⟨continuous_halve t |>.measurable, by
      rw [Measure.map_dirac' (continuous_halve t).measurable]
      simp [halve]⟩, inferInstance⟩
    (by simp) clamp

end MathlibExtTest.Dynamics.Ergodic.ExtremeInvariant
