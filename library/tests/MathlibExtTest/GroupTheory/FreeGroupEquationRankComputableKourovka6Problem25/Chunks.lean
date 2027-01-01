/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Chunks

namespace MathlibExt.GroupTheory.WordCompression

private def w : Word ℕ := [(4, false), (4, false), (1, true), (1, true), (2, false)]

example : (runPacking ℕ).pack w = [((4, 2), false), ((1, 2), true), ((2, 1), false)] := by
  decide

example : (runPacking ℕ).pack (FreeGroup.invRev w) =
    FreeGroup.invRev ((runPacking ℕ).pack w) :=
  (runPacking ℕ).pack_inverse (by simp [w, FreeGroup.IsReduced, List.isChain_cons_cons])

example : ((runPacking ℕ).pack w).IsChain (fun a b => a.1 ≠ b.1) :=
  different_runs (by simp [w, FreeGroup.IsReduced, List.isChain_cons_cons])

example : packRuns (fun i : ℕ => i + 1) [((4, true), 1), ((4, true), 2)] =
    (runPacking ℕ).pack (List.replicate 5 (4, true)) := by
  rw [packRuns_expand _ _ (by simp)]
  rfl

private def sides : List (Side (ℕ × Bool) Unit) :=
  [[.inl [(0, true), (1, true)], .inr ((), true), .inl [(1, false), (2, true)]], []]

example : ∃ c : ℕ → Bool, ∀ p : Ends ℕ Unit,
    (stretches ((sides.map p.pop).map (mapSide (pairStretch List.length c)))).flatten.length ≤
      5 := by
  obtain ⟨c, h⟩ := pair_budget sides (by
    simp [sides, stretches, List.filterMap_cons, Sum.getLeft?, List.isChain_cons_cons])
  refine ⟨c, fun p => ?_⟩
  have he := (h p List.length).1
  rw [show (stretches sides).flatten.length = 4 by decide,
    show slots sides.flatten = 1 by decide, show (stretches sides).length = 2 by decide] at he
  omega

end MathlibExt.GroupTheory.WordCompression
