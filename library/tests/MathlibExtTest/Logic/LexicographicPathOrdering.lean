/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.LexicographicPathOrdering
import Mathlib.Tactic

/-! # Lexicographic path ordering

Source: U. Waldmann, *Automated Reasoning*, winter semester 2019/20,
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf, §4.5, p. 119. The clauses
(1) and (2a) are exercised through `LpoData.spec`, and the variable condition rules out a variable
below an application in which it does not occur. -/

open FirstOrder FirstOrder.Language MathlibExt.Logic.LexicographicPathOrderingWanted
namespace LexicographicPathOrderingTest

variable {L : Language} {α : Type} [DecidableEq α] [Countable α] [Infinite α]
  [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
  [PartialOrder (Σ n, L.Functions n)]

-- Clause (1): a variable is below a unary application of it.
example (f : L.Functions 1) (x : α) :
    (lexicographicPathOrdering L α).lpo (.func f fun _ => .var x) (.var x) := by
  rw [LpoData.spec]
  refine Or.inl ⟨x, rfl, ?_, fun h => by cases h⟩
  simp [Term.varFinset]

-- Clause (2a): an application is above its own argument.
example (f : L.Functions 1) (g : L.Functions 0) (targs : Fin 0 → L.Term α) :
    (lexicographicPathOrdering L α).lpo (.func f fun _ => .func g targs) (.func g targs) := by
  rw [LpoData.spec]
  exact Or.inr ⟨1, 0, f, _, g, targs, rfl, rfl, Or.inl ⟨0, Or.inl rfl⟩⟩

-- The variable condition: a variable that does not occur in `f(x)` is not below it.
example (f : L.Functions 1) {x y : α} (hxy : x ≠ y) :
    ¬ (lexicographicPathOrdering L α).lpo (.func f fun _ => .var x) (.var y) := by
  intro h
  have hsub := lexicographicPathOrdering_varFinset_subset h
  simp [Term.varFinset] at hsub
  exact hxy hsub.symm

-- Every term below `f(x)` has no variable other than `x`.
example (f : L.Functions 1) (x : α) (t : L.Term α)
    (h : (lexicographicPathOrdering L α).lpo (.func f fun _ => .var x) t) :
    t.varFinset ⊆ {x} := by
  simpa [Term.varFinset] using lexicographicPathOrdering_varFinset_subset h

end LexicographicPathOrderingTest
