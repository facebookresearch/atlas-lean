/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.DavenportSchinzel

/-!
# Davenport–Schinzel sequence tests

The lecture-note example distinguishes subsequences from contiguous segments and order `3`
from order `4`. The other fixtures check repeated neighbours, unused symbols, the empty list,
zero parameters, and the maximum over a one-symbol alphabet.
-/

namespace Cslib.Algorithms.Lean.Geometry.DavenportSchinzel

private def exampleWord : List (Fin 3) := [0, 1, 2, 1, 0, 2, 1]

-- The five alternating entries are at zero-based positions 1, 2, 3, 5 and 6.
example : ([1, 2, 1, 2, 1] : List (Fin 3)).Sublist exampleWord := by decide

example : ¬ IsDavenportSchinzel 3 exampleWord := by
  unfold IsDavenportSchinzel
  decide

-- Kernel computation checks all ordered pairs of symbols against the length-six pattern.
example : IsDavenportSchinzel 4 exampleWord := by
  unfold IsDavenportSchinzel
  decide

example : ¬ IsDavenportSchinzel 4 ([0, 0] : List (Fin 3)) := by
  unfold IsDavenportSchinzel
  decide

-- The ambient alphabet has an unused symbol, and repetitions with a gap are allowed at order 2.
example : IsDavenportSchinzel 2 ([0, 1, 0] : List (Fin 3)) := by
  unfold IsDavenportSchinzel
  decide

example : IsDavenportSchinzel 1 ([] : List (Fin 1)) := by
  unfold IsDavenportSchinzel
  decide

example : ¬ IsDavenportSchinzel 1 ([] : List (Fin 0)) := by
  unfold IsDavenportSchinzel
  decide

example : ¬ IsDavenportSchinzel 0 ([0] : List (Fin 1)) := by
  unfold IsDavenportSchinzel
  decide

example : extremalLength 0 1 = 0 := by simp [extremalLength, IsDavenportSchinzel, csSup_empty]

example : extremalLength 1 0 = 0 := by simp [extremalLength, IsDavenportSchinzel, csSup_empty]

-- Compute the maximum directly: the singleton qualifies, and a longer list repeats a neighbour.
example (s : ℕ) (hs : 1 ≤ s) : extremalLength 1 s = 1 := by
  let lengths : Set ℕ := {k | ∃ xs : List (Fin 1), IsDavenportSchinzel s xs ∧ xs.length = k}
  have h : IsGreatest lengths 1 := by
    refine ⟨⟨[0], ⟨le_rfl, hs, List.IsChain.singleton _, ?_⟩, rfl⟩, ?_⟩
    · exact fun a b hab => (hab (Subsingleton.elim a b)).elim
    · rintro _ ⟨xs, hxs, rfl⟩
      unfold IsDavenportSchinzel at hxs
      rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩
      · decide
      · exact le_rfl
      · exact ((List.isChain_cons_cons.mp hxs.2.2.1).1 (Subsingleton.elim a b)).elim
  exact h.csSup_eq

-- A client can get the bound for an admissible word without inspecting either definition.
example (xs : List (Fin 3)) (h : IsDavenportSchinzel 4 xs) : xs.length ≤ extremalLength 3 4 :=
  (isGreatest_extremalLength (by decide) (by decide)).2 ⟨xs, h, rfl⟩

#print axioms IsDavenportSchinzel
#print axioms extremalLength
#print axioms isGreatest_extremalLength

end Cslib.Algorithms.Lean.Geometry.DavenportSchinzel
