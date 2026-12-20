/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Blossom.Bridge

/-!
# Edge-list matchings and simple graphs: tests

Closed checks: the theorems of `Blossom.Bridge` applied to small fixtures, the path
$0 - 1 - 2 - 3$ with the matchings $\{12\}$ and $\{01, 23\}$, and a path on the vertices
$5, 7, 9$ renumbered to $0, 1, 2$.
-/

set_option autoImplicit false
set_option linter.privateModule false

namespace Cslib.Algorithms.Lean.Blossom

-- The path `0 - 1 - 2 - 3`.
private abbrev pathE : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3)]

private theorem isMatching_middle : IsMatching pathE [(1, 2)] :=
  ⟨by simp [Adj], by simp⟩

private theorem isMatching_ends : IsMatching pathE [(0, 1), (2, 3)] :=
  ⟨by simp [Adj], by simp [Disj]⟩

-- The middle edge is not a maximum matching, so it has an augmenting path.
example : ∃ P, IsAugPath pathE [(1, 2)] P :=
  exists_isAugPath_of_not_isMaximum isMatching_middle
    fun h => absurd (h.2 _ isMatching_ends) (by decide)

-- Four vertices carry at most two matching edges.
example : 2 * [(0, 1), (2, 3)].length ≤ 4 :=
  two_mul_length_le (E := pathE) (by decide) isMatching_ends

-- The sublist formulation of the matching problem on the path.
example : ∃ M, IsMatching pathE M ∧ 2 ≤ M.length :=
  (exists_sublist_iff (n := 4) (by decide)).1
    ⟨[(0, 1), (2, 3)], by decide, by decide, by decide, by decide⟩

-- Renumbering `5, 7, 9` to `0, 1, 2`.
example : relabel (vertexList [(5, 7), (7, 9)]) [(5, 7), (7, 9)] = [(0, 1), (1, 2)] := by
  decide

example : ∀ e ∈ relabel (vertexList [(5, 7), (7, 9)]) [(5, 7), (7, 9)],
    e.1 < (vertexList [(5, 7), (7, 9)]).length ∧ e.2 < (vertexList [(5, 7), (7, 9)]).length ∧
      e.1 ≠ e.2 :=
  relabel_wellFormed (by decide)

example : ∃ M, IsMatching (relabel (vertexList [(5, 7), (7, 9)]) [(5, 7), (7, 9)]) M ∧
    1 ≤ M.length :=
  exists_isMatching_relabel_iff.1 ⟨[(5, 7)], ⟨by simp [Adj], by simp⟩, by decide⟩

end Cslib.Algorithms.Lean.Blossom
