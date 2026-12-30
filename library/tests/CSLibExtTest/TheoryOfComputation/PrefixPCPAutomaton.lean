/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.PrefixPCPAutomaton
meta import CSLibExt.TheoryOfComputation.PrefixPCPAutomaton

/-! # Prefix solutions and transitions of the two-tape automaton of a prefix instance -/

open Cslib.Decidability.Post Cslib.MultiTapeInfiniteWordsWanted

/-- The instance $(a, abb), (bb, aa)$ over $\{a, b\}$, with $a$ written `false` and $b$ `true`. -/
private def example₁ : List (Domino Bool) :=
  [([false], [false, true, true]), ([true, true], [false, false])]

private theorem example₁_nonempty : NonemptyWords example₁ := by
  simp [NonemptyWords, example₁]

/-- The first index of the instance above (the page's index `1`). -/
private def one₁ : Fin example₁.length := ⟨0, by decide⟩

/-- The second index of the instance above (the page's index `2`). -/
private def two₁ : Fin example₁.length := ⟨1, by decide⟩

-- The tops of dominoes `1, 2, 1, 1` and the bottoms of dominoes `1, 2` both spell `abbaa`.
#guard top ([one₁, two₁, one₁, one₁].map example₁.get) = bottom ([one₁, two₁].map example₁.get)

/-- The instance above has a prefix solution: `1211` and `12`. -/
example : PrefixPCP example₁ :=
  ⟨[one₁, two₁, one₁, one₁], [one₁, two₁], by simp, by simp, Or.inr ⟨[one₁, one₁], rfl⟩,
    by decide⟩

/-- A label puts its index on the first tape. -/
example : prefixPCPLabel (B := Bool) (2 : Fin 3) [some true, none] 0 = [(2 : Fin 3)] := rfl

/-- A label puts its word on the second tape. -/
example : prefixPCPLabel (B := Bool) (2 : Fin 3) [some true, none] 1 = [some true, none] := rfl

/-- From `X`, the automaton can read `1 | a` and move to `U`. -/
-- This is transition (1), since `u₁ = a`.
example : (PrefixPCPState.X, PrefixPCPState.U, prefixPCPLabel one₁ [some false]) ∈
    (prefixPCPAutomaton example₁ example₁_nonempty).trans :=
  PrefixPCPTransition.xu (P := example₁) one₁

/-- From `U`, the automaton can read `1 | b` and move back to `X`. -/
-- This is transition (3): `b` is not longer than `u₁ = a`, is not a prefix of it and does not
-- begin with `#`.
example : (PrefixPCPState.U, PrefixPCPState.X, prefixPCPLabel one₁ [some true]) ∈
    (prefixPCPAutomaton example₁ example₁_nonempty).trans :=
  PrefixPCPTransition.ux (P := example₁) one₁ [some true] (by simp) (by decide) (by decide)
    (by decide)
