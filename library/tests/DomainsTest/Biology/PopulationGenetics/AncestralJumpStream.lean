/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.AncestralJumpStream

open WantedExt.Biology.KilledAncestralSelectionGraphWanted
open scoped NNReal ENNReal

open MeasureTheory ProbabilityTheory

/-- At two lines with `σ = 0`, `ϑ = 1`, and `ν = (0, 1)`, each rate-one channel has first
mark probability one third by `markedLaw_event`, despite their common target. -/
private lemma first (e : WantedExt.Biology.MoranGraphicalRepresentationWanted.Channel 2)
    (he : ancestralChannelRate 0 1 ![0, 1] 2 e = 1) :
    markedLaw 0 1 ![0, 1] 2 {ω | (ω 0).2 = Mark.event 2 e} = 1 / 3 := by
  have h : totalRate 0 1 ![0, 1] 2 = 3 := by norm_num [totalRate_eq, Nat.choose]
  have hp : IsProbabilityMeasure (expMeasure 3) := isProbabilityMeasure_expMeasure (by norm_num)
  have hm := markedLaw_event 0 1 ![0, 1] 2 0 (k := 2) (by rw [h]; norm_num)
    MeasurableSet.univ (fun _ _ => rfl) e MeasurableSet.univ
  simpa [h, he] using hm

example : markedLaw 0 1 ![0, 1] 2 {ω | (ω 0).2 = Mark.event 2 (.neutral 0 1)} = 1 / 3 :=
  first _ (by simp [ancestralChannelRate])

example (i : Fin 2) :
    markedLaw 0 1 ![0, 1] 2 {ω | (ω 0).2 = Mark.event 2 (.mutation i 1)} = 1 / 3 :=
  first _ (by simp [ancestralChannelRate])

example (ν : Fin 2 → ℝ≥0) :
    ∀ᵐ ω ∂jumpLaw 1 0 ν 0, ∀ j, embeddedState 0 ω j = some 0 := by
  filter_upwards [jumpLaw_stays 1 0 ν 0 (some 0) (Or.inl rfl)] with ω h j
  induction j with
  | zero => rfl
  | succ j ih => exact h j ih
