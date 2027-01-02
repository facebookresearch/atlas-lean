/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.PomsetLanguagesExistsWellNestedOfExpression

/-!
# Tests for `Cslib.Pomset.exists_wellNested_of_expression`

The first five tests use one of the three conjuncts (well-nestedness, finite support, the
language equation) on concrete expressions over `Bool`.
-/

namespace Cslib.Pomset.Test

open PA

/-- The parallel product of a letter and the sequential iteration of another letter. -/
private def e₀ : Expr Bool := .par (.letter true) (.star (.letter false))

/-- The language equation: the recognizing state accepts `true ∥ (false · false)`. -/
example : ∃ (Q : Type) (A : PA Q Bool) (q : Q),
    par (atom true) (seq (atom false) (seq (atom false) empty)) ∈ A.language q := by
  obtain ⟨Q, A, -, q, -, -, h⟩ := exists_wellNested_of_expression e₀
  refine ⟨Q, A, q, h ▸ ⟨atom true, rfl, _, Set.mem_iUnion.mpr ⟨2, ?_⟩, rfl⟩⟩
  exact ⟨atom false, rfl, _, ⟨atom false, rfl, empty, rfl, rfl⟩, rfl⟩

/-- The language equation: a state recognizing `zero` accepts nothing. -/
example : ∃ (Q : Type) (A : PA Q Bool) (q : Q), A.language q = ∅ := by
  obtain ⟨Q, A, -, q, -, -, h⟩ := exists_wellNested_of_expression (Expr.zero : Expr Bool)
  exact ⟨Q, A, q, h⟩

/-- The language equation: the recognizing state of a parallel star accepts `true ∥ true`. -/
example : ∃ (Q : Type) (A : PA Q Bool) (q : Q),
    empty ∈ A.language q ∧ par (atom true) (par (atom true) empty) ∈ A.language q := by
  obtain ⟨Q, A, -, q, -, -, h⟩ :=
    exists_wellNested_of_expression (Expr.parallelStar (.letter true))
  refine ⟨Q, A, q, h ▸ Set.mem_iUnion.mpr ⟨0, rfl⟩, h ▸ Set.mem_iUnion.mpr ⟨2, ?_⟩⟩
  exact ⟨atom true, rfl, _, ⟨atom true, rfl, empty, rfl, rfl⟩, rfl⟩

/-- Finite support: every state of the automaton depends on finitely many states. -/
example : ∃ (Q : Type) (A : PA Q Bool) (t : A.Terminals) (q : Q),
    {r | A.Depends t.sink r q}.Finite ∧ A.language q = e₀.denote := by
  obtain ⟨Q, A, t, q, -, hf, h⟩ := exists_wellNested_of_expression e₀
  exact ⟨Q, A, t, q, hf q, h⟩

/-- Well-nestedness: the rejecting sink is never recursive, so it is sequential. -/
example : ∃ (Q : Type) (A : PA Q Bool) (t : A.Terminals),
    A.Sequential t.sink t.sink := by
  obtain ⟨Q, A, t, -, hw, -, -⟩ := exists_wellNested_of_expression e₀
  refine ⟨Q, A, t, (hw t.sink).resolve_right fun h => t.sink_rejects h.1⟩

/-- Every series-parallel rational language is recognized at a state of a well-nested,
finitely supported pomset automaton. -/
example {α : Type} [Finite α] {L : Set (Pom α)} (hL : SPRational L) :
    ∃ (Q : Type) (A : PA Q α) (t : A.Terminals) (q : Q),
      A.WellNested t ∧ A.FinitelySupported t.sink ∧ A.language q = L := by
  obtain ⟨e, rfl⟩ := hL
  exact exists_wellNested_of_expression e

end Cslib.Pomset.Test
