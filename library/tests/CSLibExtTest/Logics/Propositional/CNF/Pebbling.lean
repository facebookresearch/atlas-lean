/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.CNF.Pebbling

namespace Cslib.Logic.LegacyPL.Pebbling.Tests

private def predecessors (v : Fin 3) : Finset (Fin 3) := if v = 2 then {0, 1} else ∅

-- Two sources feed one sink; testing both negative premises distinguishes the binary rule.
private def fork : Dag 3 where
  pred := predecessors
  rank := Fin.val
  rank_lt {u v} := (by decide : ∀ u v : Fin 3, u ∈ predecessors v → u.val < v.val) u v
  indegree := by decide
  sink := 2
  sink_no_edge := by decide
  eq_sink := by decide

example : fork.formula = { {(0, true)}, {(1, true)},
    {(0, false), (1, false), (2, true)}, {(2, false)} } := by decide

example : ¬clauseSat (fun _ => false) (fork.vertexClause 0) := by
  rw [fork.vertexClause_satisfies_iff]
  decide

-- The left source can be true while the right source is false and the sink remains false.
example : clauseSat (fun x => x == 0) (fork.vertexClause 2) := by
  apply (fork.vertexClause_satisfies_iff _ _).mpr
  exact .inr ⟨1, by decide, rfl⟩

example (σ : ℕ → Bool) : ¬ Satisfies σ fork.formula := fork.unsatisfiable σ
example : ∃ σ, Satisfies σ (fork.formula.erase (fork.vertexClause 0)) :=
  fork.satisfiable_erase (by decide)

private def disjunction : Block 2 where
  eval a := a 0 || a 1
  hasTrue := ⟨fun _ => true, rfl⟩
  hasFalse := ⟨fun _ => false, rfl⟩

private def parity : Block 2 where
  eval a := xor (a 0) (a 1)
  hasTrue := ⟨fun i => i == 1, rfl⟩
  hasFalse := ⟨fun _ => false, rfl⟩

-- At variable zero the encoded indices of the two input bits are zero and one.
example : disjunction.literal (0, true) = {{(0, true), (1, true)}} := by decide
example : (disjunction.literal (0, false)).card = 3 := by decide
example : parity.literal (0, true) = {{(0, true), (1, true)}, {(0, false), (1, false)}} := by
  decide
example : parity.literal (0, false) = {{(0, true), (1, false)}, {(0, false), (1, true)}} := by
  decide

-- Distribution keeps separate blocks for different original variables.
example : disjunction.clause {(0, true), (1, true)} =
    {{(0, true), (1, true), (2, true), (3, true)}} := by decide

example : Satisfies (fun x => x == 0) (parity.clause {(0, true), (1, true)}) := by
  apply (parity.satisfies_clause_iff _ _).mpr
  exact ⟨(0, true), by decide, rfl⟩

example : ¬ Satisfies (fun _ => false) (parity.clause {(0, true), (1, true)}) := by
  rw [parity.satisfies_clause_iff]
  rintro ⟨lit, hl, hs⟩
  rcases Finset.mem_insert.mp hl with h | h
  · subst lit
    contradiction
  · obtain rfl := Finset.mem_singleton.mp h
    contradiction

-- The local sizes 1, 1, 9 and 3 for OR expand to fourteen distinct clauses.
example : (disjunction.substitute fork.formula).card = 14 := by decide

-- Substituting into an empty clause keeps contradiction; the empty formula is different.
example : parity.clause ∅ = {∅} := by decide
example : parity.substitute ∅ = ∅ := by decide

example (σ : ℕ → Bool) : ¬ Satisfies σ (parity.substitute fork.formula) :=
  parity.unsatisfiable_substituted fork σ

end Cslib.Logic.LegacyPL.Pebbling.Tests
