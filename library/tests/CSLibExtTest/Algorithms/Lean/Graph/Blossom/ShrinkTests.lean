/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Blossom.Shrink

/-!
# Shrinking and expanding a blossom: tests

Closed checks on a fixture: the triangle $0 - 1 - 2$ with the pendant edge $\{2, 3\}$ and the
matching $\{12\}$, whose blossom $[0, 1, 2]$ has the uncovered base $0$. Shrinking it leaves the
single edge $\{0, 3\}$; expanding the matching $\{03\}$ gives $\{23, 01\}$. The theorems of
`Blossom.Shrink` are applied to the fixture.
-/

set_option autoImplicit false
set_option linter.privateModule false

namespace Cslib.Algorithms.Lean.Blossom

-- The triangle `0 - 1 - 2` with the pendant edge `{2, 3}`.
private abbrev triE : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 0), (2, 3)]

example : contract [0, 1, 2] triE = [(0, 3)] := by decide

example : contract [0, 1, 2] [(1, 2)] = [] := by decide

example : expand triE [0, 1, 2] [(0, 3)] = [(2, 3), (0, 1)] := by decide

example : expand triE [0, 1, 2] [] = [(1, 2)] := by decide

private theorem isMatching_one_two : IsMatching triE [(1, 2)] :=
  ⟨by simp [Adj], by simp⟩

private theorem isBlossom_tri : IsBlossom triE [(1, 2)] [0, 1, 2] where
  nodup := by decide
  three_le := by decide
  odd := by decide
  adj := by unfold Adj; decide
  alt j hj := by
    unfold InM
    rcases j with _ | _ | j
    · decide
    · decide
    · simp only [List.length_cons, List.length_nil] at hj
      omega
  base := by unfold Covered; decide

private theorem isMatching_contract_tri : IsMatching (contract [0, 1, 2] triE) [(0, 3)] := by
  rw [show contract [0, 1, 2] triE = [(0, 3)] by decide]
  exact ⟨by simp [Adj], by simp⟩

-- Shrinking removes the one matching edge of the triangle.
example : IsMatching (contract [0, 1, 2] triE) (contract [0, 1, 2] [(1, 2)]) ∧
    (contract [0, 1, 2] [(1, 2)]).length + 1 = 1 :=
  isMatching_contract isMatching_one_two isBlossom_tri

-- `{12}` is not maximum (`{01, 23}` is larger), so neither is the shrunken matching.
example : ¬ IsMaximum (contract [0, 1, 2] triE) (contract [0, 1, 2] [(1, 2)]) :=
  not_isMaximum_contract isMatching_one_two isBlossom_tri
    fun h => absurd (h.2 [(0, 1), (2, 3)] ⟨by simp [Adj], by simp [Disj]⟩) (by decide)

-- Expanding `{03}` gives a matching with one more edge.
example : IsMatching triE (expand triE [0, 1, 2] [(0, 3)]) ∧
    (expand triE [0, 1, 2] [(0, 3)]).length = 1 + 1 :=
  expand_spec (by decide) (by decide) (by decide) (by unfold Adj; decide)
    isMatching_contract_tri

example : (contract [0, 1, 2] triE).length < triE.length :=
  length_contract_lt (u := 0) (v := 1) (by decide) (by decide) (by simp [Adj])

example : ∀ e ∈ contract [0, 1, 2] triE, e.1 < 4 ∧ e.2 < 4 :=
  contract_lt (by decide) (by decide)

example : ∀ e ∈ contract [0, 1, 2] triE, e.1 ≠ e.2 := contract_ne

end Cslib.Algorithms.Lean.Blossom
