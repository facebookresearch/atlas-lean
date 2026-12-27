/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.PositiveMeasureHits

/-!
# Tests for ergodicity tested by hits of events of positive measure

Compile-time checks for `MathlibExt.Dynamics.Ergodic.tfae_hits_of_measure_pos`: on a one-point
space with its Dirac measure the identity is ergodic, so any two events of positive measure meet
under some iterate, while for the identity on `Bool` with the uniform measure the invariant
event $\{\mathrm{true}\}$ has measure $1/2$, so some event of positive measure is not entered
almost surely.
-/

open MeasureTheory StatMech.BirkhoffAE
open scoped ENNReal

namespace MathlibExtTest.Dynamics.Ergodic.PositiveMeasureHits

open MathlibExt.Dynamics.Ergodic

-- On a one-point space with its Dirac measure, every set has measure `0` or `1`, so the identity
-- satisfies condition 1, and condition 3 follows.
example (A B : Set Unit) (hA : 0 < Measure.dirac () A) (hB : 0 < Measure.dirac () B) :
    ∃ n ≥ 1, 0 < Measure.dirac () (id^[n] ⁻¹' A ∩ B) := by
  have h := (tfae_hits_of_measure_pos (MeasurePreserving.id (Measure.dirac ()))).out 1 3
  refine h.1 (fun S _ _ => ?_) A B MeasurableSet.of_discrete MeasurableSet.of_discrete hA hB
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨u, hu⟩
  · exact Or.inl (measure_empty)
  · have hS : S = Set.univ := Set.eq_univ_of_forall fun x => by
      cases x
      cases u
      exact hu
    exact Or.inr (by rw [hS, measure_univ])

-- For the identity on `Bool` with the uniform measure, the invariant event `{true}` has measure
-- `1 / 2`, so condition 1 fails, and so does condition 2.
example : ¬ ∀ A : Set Bool, MeasurableSet A →
    0 < ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)) A →
    ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)) (⋃ n ≥ 1, id^[n] ⁻¹' A) = 1 := by
  set μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false) with hμ
  have htrue : μ {true} = 2⁻¹ := by
    simp [hμ]
  have : IsProbabilityMeasure μ := ⟨by
    simp only [hμ, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  intro h2
  have h := (tfae_hits_of_measure_pos (μ := μ) (MeasurePreserving.id _)).out 1 2
  have h1 := h.2 h2 {true} MeasurableSet.of_discrete (fun _ => Iff.rfl)
  rw [htrue] at h1
  rcases h1 with h0 | h1
  · exact ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top h0
  · exact (ENNReal.inv_lt_one.2 (by norm_num)).ne h1

end MathlibExtTest.Dynamics.Ergodic.PositiveMeasureHits
