/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.AbstractDPLL.FinalStates

/-!
# Tests for final states of Abstract DPLL with learning

The clause set consisting of the empty clause reaches the failure state in one Fail step, which
is final, and the theorem then says the clause set is unsatisfiable. A satisfiable clause set
cannot end in the failure state, and an active final state carries a model of the input.
-/

open Cslib.Algorithms.SAT.AbstractDPLL
open Cslib.Logic.LegacyPL

namespace CSLibExtTest.Algorithms.SAT.AbstractDPLL.FinalStates

/-- No rule leaves the failure state. -/
theorem basicFinal_fail : BasicFinal .fail := by
  rintro ⟨next, hstep⟩
  cases hstep

/-- The empty clause is false on the empty trail, so Fail applies at once. -/
theorem reachable_fail : Reachable .learning {[]} .fail :=
  (reachable_initial _ _).tail
    (.fail (clause := []) (by simp) (by simp [Trail.Falsifies]) (by simp [Trail.empty]))

-- The theorem then says that `{[]}` is unsatisfiable.
example : ¬∃ σ : Nat → Option Bool, ∀ c ∈ ({[]} : Finset CNFClause), SatisfiesClause σ c :=
  (reachable_basicFinal (Or.inr rfl) reachable_fail basicFinal_fail).1.mp rfl

-- A satisfiable clause set never ends in the failure state.
example {F : Finset CNFClause} {S : State} (h : Reachable .basic F S)
    (hfinal : BasicFinal S) (σ : Nat → Option Bool) (hσ : ∀ c ∈ F, SatisfiesClause σ c) :
    S ≠ .fail :=
  fun hS ↦ (reachable_basicFinal (Or.inl rfl) h hfinal).1.mp hS ⟨σ, hσ⟩

-- In an active final state the trail contains a literal of every input clause.
example {F : Finset CNFClause} {M : Trail} {formula : Finset CNFClause}
    (h : Reachable .learning F (.active M formula)) (hfinal : BasicFinal (.active M formula)) :
    ∀ c ∈ F, ∃ l ∈ c, l ∈ M.entries.map Prod.fst :=
  ((reachable_basicFinal (Or.inr rfl) h hfinal).2 M formula rfl).2.2

end CSLibExtTest.Algorithms.SAT.AbstractDPLL.FinalStates
