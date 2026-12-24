/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PurificationThreshold
import Mathlib.Tactic

open MathlibExt.GameTheory.PurificationThreshold Finset Convexity

namespace MathlibExtTest.PurificationThreshold

-- One purifier out of five: replacing the first draw favors polluting, but drawing two
-- different firms makes purification strictly cheaper. The finite average is over 20 pairs.
example : (∃ q : StdSimplex ℝ (Fin 4), saving q = -(1 / 25)) ∧
    let S : Finset (Fin 5) := {0}
    let Ω := (univ : Finset (Fin 5)).offDiag
    (∑ e ∈ Ω, if ¬(e.1 ∈ S ↔ e.2 ∈ S) then (2 : ℝ) else -1) / Ω.card = 1 / 5 := by
  constructor
  · obtain ⟨q, _, h, _⟩ := independent_threshold (1 / 5) (by constructor <;> norm_num)
    exact ⟨q, by rw [h]; norm_num⟩
  · have h := (without_replacement (N := 5) (by decide) ({0} : Finset (Fin 5))).1
    norm_num at h ⊢; exact h

-- At one sixth the best coupling can yield indifference but never a strict saving.
example : (¬∃ q : StdSimplex ℝ (Fin 4),
    (q.weights 2 + q.weights 3 = 1 / 6 ∧ q.weights 1 + q.weights 3 = 1 / 6) ∧ 0 < saving q) ∧
    ∃! q : StdSimplex ℝ (Fin 4), q.weights 2 + q.weights 3 = 1 / 6 ∧
      q.weights 1 + q.weights 3 = 1 / 6 ∧ saving q = 0 := by
  constructor
  · rw [(possible_strict (1 / 6) (by constructor <;> norm_num)).2.1]; norm_num
  · rw [coupling_range]; norm_num

-- For two firms of opposite types the second draw is forced: purifying saves two units.
example : let S : Finset (Fin 2) := {0}
    let Ω := (univ : Finset (Fin 2)).offDiag
    (∑ e ∈ Ω, if ¬(e.1 ∈ S ↔ e.2 ∈ S) then (2 : ℝ) else -1) / Ω.card = 2 := by
  have h := (without_replacement (N := 2) (by decide) ({0} : Finset (Fin 2))).1
  norm_num at h ⊢; exact h

end MathlibExtTest.PurificationThreshold
