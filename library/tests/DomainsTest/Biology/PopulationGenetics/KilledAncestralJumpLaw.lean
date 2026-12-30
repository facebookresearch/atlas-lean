/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.KilledAncestralJumpLaw

open WantedExt.Biology.KilledAncestralSelectionGraphWanted
open scoped NNReal ENNReal

open MeasureTheory

example (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (h : ∀ a, ν a ≤ 1) (hs : ν 0 + ν 1 = 1)
    (n : ℕ) : (killedAncestralSelectionGraph σ ϑ ν h hs n).val =
      (markedLaw σ ϑ ν n).map forgetMarks :=
  killedAncestralSelectionGraph_eq_map σ ϑ ν h hs n

example (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (h : ∀ a, ν a ≤ 1) (hs : ν 0 + ν 1 = 1) :
    ∀ᵐ ω ∂(killedAncestralSelectionGraph σ ϑ ν h hs 0).val,
      ∀ r, lineCount 0 ω r = some 0 := by
  filter_upwards [(killedAncestralSelectionGraph σ ϑ ν h hs 0).property.2.2.2.2.2]
    with ω hω r
  exact (hω.2.2.2.2 0 r bot_le).1 hω.2.2.2.1

-- A jump at the observation time has already happened.
example : lineCount 2 (fun _ => (1, none)) 1 = none := by
  have he : {j : ℕ | jumpTime (fun _ => (1, none)) (j + 1) ≤ ((1 : ℝ≥0) : ℝ)} = {0} := by
    ext j
    simp [jumpTime]
  rw [lineCount, he, Set.ncard_singleton]
  rfl
