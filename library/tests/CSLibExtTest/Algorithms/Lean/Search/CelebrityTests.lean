/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Search.Celebrity
import Mathlib.Tactic

/-! # Tests for finding the celebrity

Among $4$ people, person $2$ is the celebrity: everyone knows person $2$, who knows nobody, and the
others know each other. The search finds person $2$ with at most $9$ questions, and every correct
program asks at least $6$. Among three people who all know each other there is no celebrity, and the
search answers none.

Every hypothesis of the theorems is proved for these examples. -/

namespace CSLibExtTest.Algorithms.Lean.Celebrity

open Cslib Cslib.Algorithms.Lean.Celebrity

-- everyone knows person `2`, who knows nobody; the others know each other
private def K : Fin 4 → Fin 4 → Bool := fun a _ => decide (a ≠ 2)

private lemma celeb : IsCelebrity K 2 := by
  intro x hx
  simp [K, hx]

/-- The search finds person $2$ with at most $9$ questions. -/
example : (search 4).eval (oracle K) = some 2 ∧ (search 4).countQueries (oracle K) ≤ 9 :=
  ⟨(eval_search K 2).2 celeb, countQueries_search K⟩

/-- Every correct program asks at least $6$ questions on this relation. -/
example (p : FreeM (Ask 4) (Option (Fin 4)))
    (hp : ∀ (K' : Fin 4 → Fin 4 → Bool) (c : Fin 4),
      p.eval (oracle K') = some c ↔ IsCelebrity K' c) :
    6 ≤ p.countQueries (oracle K) :=
  le_countQueries p hp celeb

/-- Among three people who all know each other there is no celebrity: the search answers none. -/
example : (search 3).eval (oracle fun _ _ => true) = none := by
  rcases h : (search 3).eval (oracle fun _ _ => true) with _ | c
  · rfl
  · have := (eval_search _ c).1 h
    obtain ⟨x, hx⟩ : ∃ x : Fin 3, x ≠ c := ⟨if c = 0 then 1 else 0, by split_ifs <;> omega⟩
    exact absurd (this x hx).2 (by simp)

end CSLibExtTest.Algorithms.Lean.Celebrity
