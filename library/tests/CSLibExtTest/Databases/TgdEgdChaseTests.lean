/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.TgdEgdChase

/-!
# Tests for tuple- and equality-generating dependencies and the chase

* The empty database is globally finite.
* With no tuple-generating dependencies there are no tuple-generating triggers.
* A tuple-generating dependency with empty body and empty head holds in every database.
* With no dependencies, the chase sequence of length zero from a globally finite database is
  successful.
* The dependency that copies the unary relation `0` into the relation `1` has an active trigger
  on the database whose relation `0` holds the row `[5]` and whose relation `1` is empty.
* The equality-generating dependency equating the two columns of the relation `0` fails on the
  database whose relation `0` holds the row `[1, 2]` of distinct constants.
-/

@[expose] public section

namespace Cslib.Databases.TgdEgdChase.Tests

open Cslib.Databases.ConjunctiveQueries.WithConstants (Term)

/-- The empty database. -/
def emptyDB : ChaseDB := fun _ => ∅

-- The empty database is globally finite.
example : FiniteDB emptyDB := by
  simp [FiniteDB, emptyDB]

-- With no tuple-generating dependencies, no match is a tuple-generating trigger.
example (egds : Set EGD) (T : TGD) (σ : Match) (I : ChaseDB) :
    ¬ (chase ∅ egds).1.tgdTrigger T σ I := by
  rw [(chase ∅ egds).2.1]
  simp

-- A tuple-generating dependency with empty body and empty head holds in every database.
example (tgds : Set TGD) (egds : Set EGD) (I : ChaseDB) :
    (chase tgds egds).1.satTGD ⟨[], []⟩ I := by
  rw [(chase tgds egds).2.2.2.2.2.2.2.1]
  exact fun σ _ => ⟨σ, fun _ _ => rfl, by simp⟩

-- With no dependencies, the sequence of length zero from a globally finite database `I`, with
-- outcome `I`, is a successful chase.
example (I : ChaseDB) (hI : FiniteDB I) :
    (chase ∅ ∅).1.successful I ⟨0, fun _ => I, some I⟩ := by
  rw [(chase ∅ ∅).2.2.2.2.2.2.2.2.2.2.1, (chase ∅ ∅).2.2.2.2.2.2.2.2.2.1]
  refine ⟨⟨rfl, hI, fun _ _ => hI, fun i hi => absurd hi (Nat.not_lt_zero i),
    Or.inl ⟨I, rfl, rfl⟩⟩, I, rfl, by simp, by simp⟩

/-- The dependency `R₀(x) → R₁(x)`, which copies the unary relation `0` into the relation `1`. -/
def copyTGD : TGD := ⟨[(0, [Term.var 0])], [(1, [Term.var 0])]⟩

/-- The database whose relation `0` holds the row `[5]`, all other relations being empty. -/
def fiveDB : ChaseDB := fun r => if r = 0 then {[Term.const 5]} else ∅

-- The match sending the variable `0` to the constant `5` is an active trigger of `copyTGD` on
-- `fiveDB`: the body row is present and the relation `1` is empty.
example (egds : Set EGD) :
    (chase {copyTGD} egds).1.tgdActive copyTGD (fun _ => Term.const 5) fiveDB := by
  rw [(chase {copyTGD} egds).2.2.1, (chase {copyTGD} egds).2.1]
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · simp [copyTGD, fiveDB, Term.subst]
  · rintro ⟨τ, -, h⟩
    simpa [copyTGD, fiveDB] using h (1, [Term.var 0]) (by simp [copyTGD])

/-- The dependency `R₀(x₀, x₁) → x₀ = x₁`. -/
def eqEGD : EGD :=
  ⟨[(0, [Term.var 0, Term.var 1])], 0, 1, by simp [atomVars, Term.vars],
    by simp [atomVars, Term.vars]⟩

/-- The database whose relation `0` holds the row `[1, 2]` of distinct constants. -/
def oneTwoDB : ChaseDB := fun r => if r = 0 then {[Term.const 1, Term.const 2]} else ∅

/-- The match sending the variable `0` to the constant `1` and every other variable to `2`. -/
def oneTwo : Match := fun v => if v = 0 then Term.const 1 else Term.const 2

-- The equality step of `eqEGD` on `oneTwoDB` with the match `oneTwo` fails: it would equate the
-- distinct constants `1` and `2`.
example (tgds : Set TGD) : (chase tgds {eqEGD}).1.egdStep eqEGD oneTwo oneTwoDB none := by
  have hfin : FiniteDB oneTwoDB := by
    refine (Set.finite_singleton 0).subset fun r hr => ?_
    by_contra h
    exact hr (by simp [oneTwoDB, show r ≠ 0 from h])
  have htrig : (chase tgds {eqEGD}).1.egdTrigger eqEGD oneTwo oneTwoDB := by
    rw [(chase tgds {eqEGD}).2.2.2.2.1]
    exact ⟨rfl, by simp [eqEGD, oneTwoDB, oneTwo, Term.subst]⟩
  have hact : (chase tgds {eqEGD}).1.egdActive eqEGD oneTwo oneTwoDB := by
    rw [(chase tgds {eqEGD}).2.2.2.2.2.1]
    exact ⟨htrig, by simp [eqEGD, oneTwo]⟩
  rw [(chase tgds {eqEGD}).2.2.2.2.2.2.1]
  exact ⟨rfl, hfin, fun _ h => absurd h (by simp), htrig, hact,
    Or.inr ⟨rfl, 1, 2, by simp [eqEGD, oneTwo], by simp [eqEGD, oneTwo], by decide⟩⟩

end Cslib.Databases.TgdEgdChase.Tests
