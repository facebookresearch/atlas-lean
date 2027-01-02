/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.MinimallyUnsatisfiable
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

/-!
# Tests for minimally unsatisfiable formulas

The examples apply the theorem to the empty clause alone, with $0$ variables and $1$ clause, and to
the formula $x \wedge (\lnot x \vee y) \wedge \lnot y$, with $2$ variables and $3$ clauses, after
checking that each is unsatisfiable while every proper subset of its clauses is satisfiable. No
example assumes a hypothesis.
-/

namespace Cslib.Algorithms.SAT.MinimallyUnsatisfiable

open Cslib.Logic.LegacyPL Finset

-- The empty clause alone.
private def emptyClause : CNF := [[]]

-- The formula `x ∧ (¬x ∨ y) ∧ ¬y`.
private def chain : CNF := [[(0, true)], [(0, false), (1, true)], [(1, false)]]

-- A set of clauses satisfied by an assignment of the variables `0` and `1` is satisfiable.
private theorem satOn_of_fin2 {φ : CNF} {S : Finset (Fin φ.length)}
    (h : ∃ a : Fin 2 → Bool, ∀ j ∈ S, ∃ l ∈ φ.get j, a (Fin.ofNat 2 l.1) = l.2 ∧ l.1 < 2) :
    ∃ v : ℕ → Bool, ∀ j ∈ S, ∃ x b, (x, b) ∈ φ.get j ∧ v x = b := by
  obtain ⟨a, ha⟩ := h
  refine ⟨fun x => a (Fin.ofNat 2 x), fun j hj => ?_⟩
  obtain ⟨⟨x, b⟩, hl, hab, -⟩ := ha j hj
  exact ⟨x, b, hl, hab⟩

/-- The empty clause alone has $0$ variables, fewer than its $1$ clause. -/
example : emptyClause.vars.card < emptyClause.length := by
  refine card_vars_lt_length ?_ fun S hS => ⟨fun _ => true, fun j hj => ?_⟩
  · rintro ⟨v, hv⟩
    obtain ⟨x, b, hxb, -⟩ := hv [] (by simp [emptyClause])
    simp at hxb
  · refine absurd (eq_univ_of_forall fun k => ?_) hS
    have h1 : emptyClause.length = 1 := rfl
    have hjk : j = k := Fin.ext (by have := j.2; have := k.2; omega)
    exact hjk ▸ hj

/-- The formula $x \wedge (\lnot x \vee y) \wedge \lnot y$ has $2$ variables, fewer than its $3$
clauses. -/
example : chain.vars.card < chain.length := by
  refine card_vars_lt_length ?_ fun S hS => satOn_of_fin2 ?_
  · rintro ⟨v, hv⟩
    obtain ⟨x, b, h1, h1'⟩ := hv [(0, true)] (by simp [chain])
    obtain ⟨y, c, h2, h2'⟩ := hv [(0, false), (1, true)] (by simp [chain])
    obtain ⟨z, d, h3, h3'⟩ := hv [(1, false)] (by simp [chain])
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1 h2 h3
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h3
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h1'] at h2'
      exact Bool.noConfusion h2'
    · rw [h3'] at h2'
      exact Bool.noConfusion h2'
  · revert S
    decide

end Cslib.Algorithms.SAT.MinimallyUnsatisfiable
