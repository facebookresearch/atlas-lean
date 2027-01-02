/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.ToveyOccurrences

/-!
# Tests for satisfiability with few occurrences

The examples check that for $k = 0$ the formula made of one empty clause meets the hypotheses on the
variables and on the occurrences and is unsatisfiable; that for $k = 1$ the bound cannot be raised
to $k + 1$: the formula $x \wedge \neg x$ has one variable in each clause, its variable occurs in
$2$ clauses, and it is unsatisfiable; and that for $k = 3$ the formula of the $4$ clauses on the
sets of $3$ of $4$ variables, each variable in $3$ clauses, is satisfiable by the theorem. No
example assumes a hypothesis.
-/

namespace Cslib.Algorithms.SAT.ToveyOccurrences

open Cslib.Logic.LegacyPL

/-- For $k = 0$: the formula made of one empty clause has at least $0$ variables in each clause,
every variable occurs in $0$ clauses, and it is unsatisfiable. -/
example : (∀ C ∈ ([[]] : CNF), 0 ≤ C.vars.card) ∧
    (∀ x : ℕ, ([[]] : CNF).countP (fun C => x ∈ C.vars) ≤ 0) ∧ ¬ CNFSat [[]] := by
  refine ⟨fun _ _ => Nat.zero_le _, fun x => by simp, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨x, b, hxb, -⟩ := hv [] (by simp)
  simp at hxb

/-- For $k = 1$: the formula $x \wedge \neg x$ has one variable in each clause, its variable occurs
in $2$ clauses, and it is unsatisfiable. -/
example : (∀ C ∈ ([[(0, true)], [(0, false)]] : CNF), 1 ≤ C.vars.card) ∧
    ([[(0, true)], [(0, false)]] : CNF).countP (fun C => 0 ∈ C.vars) = 2 ∧
    ¬ CNFSat [[(0, true)], [(0, false)]] := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨x, b, hxb, hx⟩ := hv [(0, true)] (by simp)
  obtain ⟨y, c, hyc, hy⟩ := hv [(0, false)] (by simp)
  simp only [List.mem_singleton, Prod.mk.injEq] at hxb hyc
  obtain ⟨rfl, rfl⟩ := hxb
  obtain ⟨rfl, rfl⟩ := hyc
  rw [hx] at hy
  exact Bool.noConfusion hy

/-- For $k = 3$: the $4$ clauses on the sets of $3$ of the variables $0, 1, 2, 3$, with these signs,
each variable in $3$ clauses, form a satisfiable formula. -/
example : CNFSat [[(0, true), (1, true), (2, false)], [(0, false), (1, true), (3, true)],
    [(0, true), (2, true), (3, false)], [(1, false), (2, false), (3, false)]] := by
  refine cnfSat_of_occurrences _ (k := 3) (by decide) (by decide) fun x => ?_
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | x + 4 => simp

end Cslib.Algorithms.SAT.ToveyOccurrences
