/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.SeededClonesLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# An exponential source with three clone growth rates

With source intensity `exp t`, the seeded count divided by `exp t` for rates `(b, d) = (0, 0)`
and by `t exp t` for `(1, 0)` converges almost surely to one. For `(2, 0)`, division by `exp(2 t)`
gives a strictly positive almost-sure limit with mean one. A separate single-founder test checks
that the variance equals `2 * b * t` when `b = d ≥ 0` and `t ≥ 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real
open Domains.Biology.CancerGenomics.SequentialMutants
open WantedExt.Biology.CancerGenomics.SequentialMutantsWanted
open scoped NNReal

private lemma source_growth :
    Tendsto (fun t : ℝ => exp t / (t ^ (0 : ℝ) * exp (1 * t))) atTop (𝓝 1) := by
  simp

private abbrev expSourceLaw (b d : ℝ≥0) :=
  ae_tendsto_seededClones exp (fun t _ => (exp_pos t).le)
    (fun _ _ => continuous_exp.continuousWithinAt)
    (fun t _ => ⟨exp t, continuous_exp.continuousWithinAt⟩)
    (x := 1) (δ := 1) (r := 0) one_pos one_pos le_rfl source_growth b d

-- Immobile, immortal founders: every arrival contributes exactly one cell.
example : ∀ᵐ w ∂seedInputMeasure 0 0,
    Tendsto (fun t => seededClones exp 0 0 w t / exp t) atTop (𝓝 1) := by
  simpa using (expSourceLaw 0 0).1 (by norm_num)

-- At critical growth the additional factor of time is necessary.
example : ∀ᵐ w ∂seedInputMeasure 1 0,
    Tendsto (fun t => seededClones exp 1 0 w t / (t * exp t)) atTop (𝓝 1) := by
  simpa using (expSourceLaw 1 0).2.1 (by norm_num)

-- In the fast regime the integrable limit dominates a surviving clone.
example : ∃ V : SeedInput → ℝ,
    (∀ᵐ w ∂seedInputMeasure 2 0, 0 < V w ∧
      Tendsto (fun t => seededClones exp 2 0 w t / exp (2 * t)) atTop (𝓝 (V w))) ∧
      Integrable V (seedInputMeasure 2 0) ∧ ∫ w, V w ∂seedInputMeasure 2 0 = 1 := by
  obtain ⟨V, hV, hi, hm⟩ := (expSourceLaw 2 0).2.2 (by norm_num)
  refine ⟨V, by simpa using hV, hi, ?_⟩
  have h (s : ℝ) : exp (-(2 * s)) * exp s = exp (-1 * s) := by
    rw [← exp_add]
    congr 1
    ring
  simpa [h, integral_exp_Iic] using hm

-- At equal birth and death rates, the single-founder variance is `2 * b * t`.
example (b : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    Var[(fun w => (cellCount (cloneRates b b) 1 1 w t : ℝ)); exactMeasure (cloneRates b b) 1] =
      2 * b * t := by
  simpa [Seeded.area, two_mul] using (Seeded.single_clone_variance b b ht).2
