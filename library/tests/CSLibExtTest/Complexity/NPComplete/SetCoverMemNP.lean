/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SetCoverMemNP

/-!
# SET COVER certificates on noncanonical inputs

The payloads `[false]` and `[false, true]` both decode to `2`. Repeating a row is allowed,
but listing `2` twice within one row makes an instance malformed, even if another row covers
the whole universe.
-/

namespace CSLibExtTest.Complexity.NPComplete.SetCoverMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.SetCover

private def input (rest : List Bool) : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++ (delimit (delimit (delimit [false] ++ rest) ++
    bitEncode ([[2], [0, 1, 2]] : List (List ℕ))) ++ bitEncode (1 : ℕ))

private theorem good : setCoverDec (input []) = true := by
  have h : bitDecode (α := SetCoverInstance) (input []) =
      some (3, [[2], [2], [0, 1, 2]], 1) := by decide
  simp only [setCoverDec, h, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, [[0, 1, 2]], by decide, by decide, by decide⟩

private theorem bad : setCoverDec (input (delimit [false, true])) = false := by
  have h : bitDecode (α := SetCoverInstance) (input (delimit [false, true])) =
      some (3, [[2, 2], [2], [0, 1, 2]], 1) := by decide
  have hw : ¬ WellFormed (3, [[2, 2], [2], [0, 1, 2]], 1) := by unfold WellFormed; decide
  simp [setCoverDec, h, hw]

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (input []).length ∧ V (input [], w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval (input (delimit [false, true])).length ∧
      V (input (delimit [false, true]), w) = true := by
  obtain ⟨p, V, hp, he⟩ := setCover_mem_NP
  exact ⟨p, V, hp, (he _).mp good, fun h => Bool.false_ne_true (bad.symm.trans ((he _).mpr h))⟩

end CSLibExtTest.Complexity.NPComplete.SetCoverMemNP
