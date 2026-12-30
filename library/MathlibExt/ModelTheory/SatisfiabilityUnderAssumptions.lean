/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.ManySortedBackgroundTheory
public import Mathlib.Data.Set.Image
public import Std.Sat.CNF.Literal

/-!
# Satisfiability under temporary assumptions

The semantic context fixes a logic, its asserted formulas and the meanings of its
Boolean constants. Only the list of assumed literals varies between queries.
-/

@[expose] public section

namespace MathlibExt.ModelTheory.ManySorted

open Std.Sat (Literal)

/-- A context for satisfiability queries. `Model` ranges over the models of the
fixed logic and `Const` over exactly the declared or defined Boolean constant names.
Formulas are represented by their truth predicates on models.

Source: [C. Barrett, P. Fontaine and C. Tinelli, *The SMT-LIB Standard*, version 2.6,
release 2024-09-20 (§4.2.5)][barrett2024smtlib] (not read; unverified) -/
structure SMTContext (Model Const : Type*) where
  /-- The formulas asserted in the context. -/
  assertions : Set (Model → Prop)
  /-- The Boolean value of each available constant in each model. -/
  value : Model → Const → Bool

namespace SMTContext

variable {Model Const : Type*}

/-- Satisfiability under a finite list of assumptions means that one model satisfies
every assertion and every listed literal. A `Std.Sat.Literal` pairs a constant name
with `true` for the positive literal or `false` for its negation.

Source: [C. Barrett, P. Fontaine and C. Tinelli, *The SMT-LIB Standard*, version 2.6,
release 2024-09-20 (§4.2.5)][barrett2024smtlib] (not read; unverified) -/
def SatisfiableUnder (C : SMTContext Model Const) (L : List (Literal Const)) : Prop :=
  ∃ m, (∀ φ ∈ C.assertions, φ m) ∧ ∀ l ∈ L, C.value m l.1 = l.2

section

variable {sig : Signature} (T : BackgroundTheory sig) (F : Set (Structure sig → Prop))
  (value : Structure sig → Const → Bool)

/-- Restrict the assertions and the interpretation of Boolean constants to the
structures in `BackgroundTheory.models`. -/
def ofBackgroundTheory : SMTContext T.models Const where
  assertions := (fun φ (m : T.models) => φ m.val) '' F
  value m := value m.val

/-- The query in the restricted context has a witness exactly when some structure
in the background theory satisfies all the assertions and the signed assumptions. -/
theorem satisfiableUnder_ofBackgroundTheory_iff (L : List (Literal Const)) :
    (ofBackgroundTheory T F value).SatisfiableUnder L ↔
      ∃ m ∈ T.models, (∀ φ ∈ F, φ m) ∧ ∀ l ∈ L, value m l.1 = l.2 := by
  simp only [SatisfiableUnder, ofBackgroundTheory, Set.forall_mem_image, Subtype.exists,
    exists_prop]

end

/-- With no assumptions, the query asks only for a model of the assertions. -/
theorem satisfiableUnder_nil (C : SMTContext Model Const) :
    C.SatisfiableUnder [] ↔ ∃ m, ∀ φ ∈ C.assertions, φ m := by
  simp [SatisfiableUnder]

/-- The possible answers to a satisfiability query.

Source: [C. Barrett, P. Fontaine and C. Tinelli, *The SMT-LIB Standard*, version 2.6,
release 2024-09-20 (§4.2.5)][barrett2024smtlib] (not read; unverified) -/
inductive Answer where
  /-- There is a satisfying model. -/
  | sat
  /-- There is no satisfying model. -/
  | unsat
  /-- The answer is inconclusive. -/
  | unknown

/-- The meaning of a `check-sat-assuming` answer. The semantic context, including
its assertions, stays unchanged. A `sat` answer asserts satisfiability under the
given assumptions, `unsat` asserts its negation, and `unknown` asserts neither.

Source: [C. Barrett, P. Fontaine and C. Tinelli, *The SMT-LIB Standard*, version 2.6,
release 2024-09-20 (§4.2.5)][barrett2024smtlib] (not read; unverified) -/
def CheckSatAssuming (C : SMTContext Model Const) (L : List (Literal Const)) (ans : Answer)
    (after : SMTContext Model Const) : Prop :=
  after = C ∧ match ans with
    | .sat => C.SatisfiableUnder L
    | .unsat => ¬ C.SatisfiableUnder L
    | .unknown => True

/-- For an unchanged context the two definitive replies are logical negations. -/
theorem checkSatAssuming_unsat_iff_not_sat (C : SMTContext Model Const) (L : List (Literal Const)) :
    C.CheckSatAssuming L .unsat C ↔ ¬ C.CheckSatAssuming L .sat C := by
  simp [CheckSatAssuming]

/-- An inconclusive reply constrains only the context after the query. -/
theorem checkSatAssuming_unknown_iff (C : SMTContext Model Const) (L : List (Literal Const))
    (after : SMTContext Model Const) : C.CheckSatAssuming L .unknown after ↔ after = C := by
  simp [CheckSatAssuming]

/-- The context with two Boolean names $p$ and $q$, numbered 0 and 1, all
Boolean valuations as models, and the sole assertion $p ∨ q$.

Source: [C. Barrett, P. Fontaine and C. Tinelli, *The SMT-LIB Standard*, version 2.6,
release 2024-09-20 (§4.2.5)][barrett2024smtlib] (not read; unverified) -/
def disjunctionContext : SMTContext (Fin 2 → Bool) (Fin 2) where
  assertions := {fun v => v 0 = true ∨ v 1 = true}
  value := id

/-- For the assertion $p ∨ q$, a query assuming both negations admits the answer
`unsat` and a subsequent query without assumptions admits `sat` in the same context.

Source: [C. Barrett, P. Fontaine and C. Tinelli, *The SMT-LIB Standard*, version 2.6,
release 2024-09-20 (§4.2.5)][barrett2024smtlib] (not read; unverified) -/
theorem disjunction_unsat_then_sat :
    disjunctionContext.CheckSatAssuming [(0, false), (1, false)] .unsat disjunctionContext ∧
    disjunctionContext.CheckSatAssuming [] .sat disjunctionContext := by
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · rintro ⟨v, hF, hL⟩
    have h : v 0 = true ∨ v 1 = true := hF _ (Set.mem_singleton _)
    have hp : v 0 = false := hL (0, false) (by simp)
    have hq : v 1 = false := hL (1, false) (by simp)
    simp [hp, hq] at h
  · exact (satisfiableUnder_nil _).mpr ⟨fun _ => true, by simp [disjunctionContext]⟩

end SMTContext

end MathlibExt.ModelTheory.ManySorted
