/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.IndexedCounterGrammar

namespace Cslib.Language.IndexedCounterGrammar.Tests

open Relation

-- On the form `a 0γ 1`, `:R #` appends `#` to the counter word of `0`, the first nonterminal,
-- and leaves `a` and `1` unchanged.
example : appendCounter [.terminal 'a', .nonterminal 0 [.gamma], .nonterminal 1 []]
      [CounterSymbol.bottom] =
    [.terminal 'a', .nonterminal (0 : ℕ) [.gamma, .bottom], .nonterminal 1 []] := by
  simp

-- The terminal word `a` has no nonterminal, so `a :R # = a`: the counter word `#` is discarded.
example : appendCounter [Item.terminal (N := ℕ) 'a'] [CounterSymbol.bottom] =
    [.terminal 'a'] := by
  simp

-- The terminals `a` and `b` are `false` and `true`. The productions are `S → A#`, `A → a A γ`
-- (form (T1), pushing `γ`), `A γ → b` (form (T1), popping `γ`) and `A # → b A #` (form (T2)).
private def G : IndexedCounterGrammar Unit Bool where
  finiteNonterminals := inferInstance
  finiteTerminals := inferInstance
  productions := {.startNonterminal (),
    .anyCounter () false [.terminal false, .nonterminal () [.gamma]],
    .anyCounter () true [.terminal true], .atBottom () [true] () [] []}
  finite_productions := by simp
  bottom_once _ _ _ _ _ h := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, false_or] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    simp

private theorem step_start : Step G .start (.form [.nonterminal () [.bottom]]) :=
  .startNonterminal (by simp [G])

-- `A #` pushes: `A # ⇒_R a A γ #`.
private theorem step_push : Step G (.form [.nonterminal () [.bottom]])
    (.form [.terminal false, .nonterminal () [.gamma, .bottom]]) := by
  have h := Step.anyCounter (G := G) (A := ()) (pop := false)
    (Θ := [.terminal false, .nonterminal () [.gamma]]) (by simp [G]) [] 0 []
  simpa using h

-- `a A γ #` pops: `a A γ # ⇒_R a b`, and the remaining counter word `#` is discarded.
private theorem step_pop : Step G (.form [.terminal false, .nonterminal () [.gamma, .bottom]])
    (.form [.terminal false, .terminal true]) := by
  have h := Step.anyCounter (G := G) (A := ()) (pop := true) (Θ := [.terminal true])
    (by simp [G]) [false] 0 []
  simpa using h

example : [false, true] ∈ G.languageR :=
  mem_languageR.mpr <| (ReflTransGen.single step_start).tail step_push |>.tail step_pop

-- The (T2) production `A # → b A #` of `G` applies at the counter word `#`: `A # ⇒_R b A #`.
example : Step G (.form [.nonterminal () [.bottom]])
    (.form [.terminal true, .nonterminal () [.bottom]]) :=
  .atBottom (u₁ := [true]) (β₁ := []) (Θ := []) (by simp [G]) [] []

end Cslib.Language.IndexedCounterGrammar.Tests
