/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.SafeConjunctiveQueries

/-!
# Tests for safe conjunctive queries

Queries over a binary relation `R` (relation `0`), with variables `x, y = 0, 1`:
* The boundary query `Q(x) :-` (head `[x]`, empty body) is not safe. On the empty database
  every one-element tuple is an answer, so the answer set is infinite and leaves the (empty)
  active domain, while the active-domain semantics and `answersFin` give no answer: the
  active-domain lemmas do not apply to it.
* `Q(x, x, 7) :- R(x, y)` is safe; on the facts `R(1, 2)` and `R(3, 4)`, with the fact `[9]`
  in relation `1`, which the query does not name, its answers are `[1, 1, 7]` and
  `[3, 3, 7]`, computed by head reconstruction over the active domain `{1, 2, 3, 4, 7}` (the
  repeated variable repeats its value, the constant `7` is kept, `9` is left out).
* `Q(y, x, y) :- R(x, y)` fixes the head-variable order `[0, 1]`.
* `Q(x, z) :- R(x, y), S(y, z)`, with `S` relation `1` and `z = 2`, joins two atoms on the
  body-only variable `y`: on `R(1, 2)`, `R(3, 4)`, `S(2, 3)` and `S(1, 4)` its only answer is
  `[1, 3]`.
* `Q(7) :-` (a constant head, empty body) is safe, with the single answer `[7]`.
-/

@[expose] public section

namespace Cslib.Databases.SafeConjunctiveQueriesTests

open Cslib.Databases.ConjunctiveQueries (DB CQ)
open Cslib.Databases.ConjunctiveQueries.WithConstants

/-- The empty database: no relation has a fact. -/
def emptyDB : DB := fun _ => ∅

/-- The boundary query `Q(x) :-`: head `[x]`, empty body. -/
def boundary : Query := ⟨[.var 0], []⟩

/-- The boundary query is not safe: its head variable occurs in no body atom. -/
theorem not_safe_boundary : ¬ boundary.Safe := by
  decide

/-- On the empty database, every one-element tuple is an answer of the boundary query:
assignments range over all of `ℕ` and the empty body is satisfied by each of them. -/
theorem answers_boundary : answers emptyDB boundary = Set.range fun n : ℕ => [n] := by
  ext t
  constructor
  · rintro ⟨σ, -, rfl⟩
    exact ⟨σ 0, rfl⟩
  · rintro ⟨n, rfl⟩
    refine ⟨fun _ => n, ?_, rfl⟩
    intro a ha
    simp [boundary] at ha

/-- The boundary query has infinitely many answers on the empty database. -/
theorem not_finite_answers_boundary : ¬ (answers emptyDB boundary).Finite := by
  rw [answers_boundary]
  intro hfin
  have hinj : Function.Injective (fun n : ℕ => [n]) := by
    intro a b h
    simpa using h
  exact Set.infinite_range_of_injective hinj hfin

/-- The active domain of the empty database for the boundary query is empty. -/
theorem activeDomain_boundary : activeDomain emptyDB boundary = ∅ := by
  decide

/-- The conclusion of `mem_activeDomain_of_mem_answers` fails for the boundary query: an
answer has a value outside the active domain. -/
theorem not_forall_mem_activeDomain_boundary :
    ¬ ∀ t ∈ answers emptyDB boundary, ∀ x ∈ t, x ∈ activeDomain emptyDB boundary := by
  intro h
  have hmem : [0] ∈ answers emptyDB boundary := by
    rw [answers_boundary]
    exact ⟨0, rfl⟩
  have hx := h [0] hmem 0 (by simp)
  rw [activeDomain_boundary] at hx
  simp at hx

/-- Under active-domain semantics the boundary query has no answer on the empty database, so
the two semantics differ on this unsafe query. -/
theorem answersAdom_boundary : answersAdom emptyDB boundary = ∅ := by
  ext t
  constructor
  · rintro ⟨σ, -, hadom, rfl⟩
    have h0 : (0 : ℕ) ∈ boundary.varOrder := by decide
    have hmem := hadom 0 h0
    rw [activeDomain_boundary] at hmem
    simp at hmem
  · intro ht
    simp at ht

/-- `answersFin` of the boundary query on the empty database is empty, so for this unsafe query
it is a proper subset of the answer set. -/
theorem answersFin_boundary : answersFin emptyDB boundary = ∅ := by
  decide

/-- The database whose relation `0` holds the facts `R(1, 2)` and `R(3, 4)`, and whose
relation `1` holds the fact `[9]`. -/
def twoFacts : DB := fun r => if r = 0 then {[1, 2], [3, 4]} else if r = 1 then {[9]} else ∅

/-- `Q(x, x, 7) :- R(x, y)`: a repeated head variable and a head constant. -/
def repeated : Query := ⟨[.var 0, .var 0, .const 7], [(0, [.var 0, .var 1])]⟩

/-- `Q(x, x, 7) :- R(x, y)` is safe. -/
theorem safe_repeated : repeated.Safe := by
  decide

/-- The head-variable order of `Q(x, x, 7) :- R(x, y)` lists `x` once. -/
theorem headOrder_repeated : repeated.headOrder = [0] := by
  decide

/-- Head reconstruction repeats the value of `x` and keeps the constant `7`. -/
theorem reconstruct_repeated : repeated.reconstruct [5] = [5, 5, 7] := by
  decide

/-- The active domain contains the values of the facts and the head constant `7`. -/
theorem activeDomain_repeated : activeDomain twoFacts repeated = {1, 2, 3, 4, 7} := by
  decide

/-- The value `9`, stored only in relation `1`, which the query does not name, is not in the
active domain. -/
theorem not_mem_activeDomain_repeated : 9 ∉ activeDomain twoFacts repeated := by
  decide

/-- The finite answer set, computed over the active domain. -/
theorem answersFin_repeated : answersFin twoFacts repeated = {[1, 1, 7], [3, 3, 7]} := by
  decide

/-- The answer set of `Q(x, x, 7) :- R(x, y)` on `twoFacts`, read off `coe_answersFin`. -/
theorem answers_repeated : answers twoFacts repeated = {[1, 1, 7], [3, 3, 7]} := by
  rw [← coe_answersFin safe_repeated, answersFin_repeated]
  simp

/-- `Q(y, x, y) :- R(x, y)`. -/
def swapped : Query := ⟨[.var 1, .var 0, .var 1], [(0, [.var 0, .var 1])]⟩

/-- The head-variable order of `Q(y, x, y) :- R(x, y)` is `[x, y]` (`List.dedup` keeps the last
occurrence of `y`). -/
theorem headOrder_swapped : swapped.headOrder = [0, 1] := by
  decide

/-- Head reconstruction from the values `x = 1, y = 2`. -/
theorem reconstruct_swapped : swapped.reconstruct [1, 2] = [2, 1, 2] := by
  decide

/-- The database with `R(1, 2)` and `R(3, 4)` in relation `0` and `S(2, 3)` and `S(1, 4)` in
relation `1`. -/
def joinFacts : DB := fun r =>
  if r = 0 then {[1, 2], [3, 4]} else if r = 1 then {[2, 3], [1, 4]} else ∅

/-- `Q(x, z) :- R(x, y), S(y, z)`, with `x, y, z = 0, 1, 2`: two atoms share the body-only
variable `y`. -/
def joinQuery : Query := ⟨[.var 0, .var 2], [(0, [.var 0, .var 1]), (1, [.var 1, .var 2])]⟩

/-- `Q(x, z) :- R(x, y), S(y, z)` is safe. -/
theorem safe_joinQuery : joinQuery.Safe := by
  decide

/-- Both atoms are checked under one assignment: only `R(1, 2)` and `S(2, 3)` agree on `y`. -/
theorem answersFin_joinQuery : answersFin joinFacts joinQuery = {[1, 3]} := by
  decide +kernel

/-- The answer set of `Q(x, z) :- R(x, y), S(y, z)` on `joinFacts`, read off `coe_answersFin`. -/
theorem answers_joinQuery : answers joinFacts joinQuery = {[1, 3]} := by
  rw [← coe_answersFin safe_joinQuery, answersFin_joinQuery]
  simp

/-- The unused `7` does not replace the default `0`. -/
theorem extend_nil_surplus : extend [] [7] 0 42 = 0 := by
  decide

/-- `Q(7) :-`: a constant head and an empty body. -/
def constHead : Query := ⟨[.const 7], []⟩

/-- `Q(7) :-` is safe as this instance: its head mentions no variable. -/
theorem safe_constHead : constHead.Safe := by
  decide

/-- `Q(7) :-` has the single answer `[7]` on the empty database. -/
theorem answers_constHead : answers emptyDB constHead = {[7]} := by
  ext t
  constructor
  · rintro ⟨σ, -, rfl⟩
    simp [constHead, Term.eval]
  · intro ht
    simp only [Set.mem_singleton_iff] at ht
    subst ht
    refine ⟨fun _ => 0, ?_, rfl⟩
    intro a ha
    simp [constHead] at ha

/-- The embedding of the constant-free `Q(x) :- R(y, x)` is safe. -/
theorem safe_ofCQ_example : (ofCQ (⟨[0], [(0, [1, 0])]⟩ : CQ)).Safe := by
  decide

end Cslib.Databases.SafeConjunctiveQueriesTests
