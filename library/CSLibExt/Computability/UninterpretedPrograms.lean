/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Language
public import Mathlib.ModelTheory.Semantics

/-!
# Uninterpreted programs

The syntax of uninterpreted while programs over an algebraic signature, their complete and partial
executions, the terms computed along an execution, its equality and disequality assumes, the
evaluation of ground terms in a data model, and the compilation of a Boolean equality
postcondition into tests. The definitions follow Mathur, Madhusudan and Viswanathan,
arXiv:1811.00192v4, §2.
-/

@[expose] public section

universe u v w

namespace UninterpretedPrograms

/-- **Algebraic signature with initial-value constants.** An algebraic signature with a
distinct initial-value constant for each variable. -/
structure Signature (V : Type v) where
  language : FirstOrder.Language.{u, u}
  algebraic : language.IsAlgebraic
  initial : V → language.Constants
  initial_injective : Function.Injective initial

abbrev GroundTerm {V : Type v} (S : Signature.{u, v} V) := S.language.Term Empty

inductive Condition (V : Type v) where
  | equal : V → V → Condition V
  | different : V → V → Condition V

def Condition.negate {V : Type v} : Condition V → Condition V
  | .equal x y => .different x y
  | .different x y => .equal x y

inductive Letter {V : Type v} (S : Signature.{u, v} V) where
  | copy : V → V → Letter S
  | apply : ∀ {n : Nat}, V → S.language.Functions (n + 1) →
      (Fin (n + 1) → V) → Letter S
  | assume : Condition V → Letter S

inductive Program {V : Type v} (S : Signature.{u, v} V) where
  | skip : Program S
  | copy : V → V → Program S
  | apply : ∀ {n : Nat}, V → S.language.Functions (n + 1) →
      (Fin (n + 1) → V) → Program S
  | assume : Condition V → Program S
  | seq : Program S → Program S → Program S
  | branch : Condition V → Program S → Program S → Program S
  | loop : Condition V → Program S → Program S

open scoped Computability

def executions {V : Type v} (S : Signature.{u, v} V) :
    Program S → _root_.Language (Letter S)
  | .skip => 1
  | .copy x y => {[.copy x y]}
  | .apply x f args => {[.apply x f args]}
  | .assume c => {[.assume c]}
  | .seq s₁ s₂ => executions S s₁ * executions S s₂
  | .branch c s₁ s₂ =>
      {[.assume c]} * executions S s₁ + {[.assume c.negate]} * executions S s₂
  | .loop c body => ({[.assume c]} * executions S body)∗ * {[.assume c.negate]}

def partialExecutions {V : Type v} (S : Signature.{u, v} V) (s : Program S) :
    Set (List (Letter S)) :=
  {σ | ∃ ρ ∈ executions S s, σ.IsPrefix ρ}

noncomputable def step {V : Type v} (S : Signature.{u, v} V)
    (state : V → GroundTerm S) (letter : Letter S) : V → GroundTerm S := by
  classical
  exact match letter with
    | .copy x y => Function.update state x (state y)
    | .apply x f args => Function.update state x (.func f (fun i => state (args i)))
    | .assume _ => state

noncomputable def computed {V : Type v} (S : Signature.{u, v} V)
    (ρ : List (Letter S)) : V → GroundTerm S :=
  ρ.foldl (step S) (fun x => (S.initial x).term)

def terms {V : Type v} (S : Signature.{u, v} V) (ρ : List (Letter S)) :
    Set (GroundTerm S) :=
  {t | ∃ σ, σ.IsPrefix ρ ∧ ∃ x, computed S σ x = t}

def equalityAssumptions {V : Type v} (S : Signature.{u, v} V)
    (ρ : List (Letter S)) : Set (GroundTerm S × GroundTerm S) :=
  {p | ∃ σ x y, (σ ++ [.assume (.equal x y)]).IsPrefix ρ ∧
    p = (computed S σ x, computed S σ y)}

def disequalityAssumptions {V : Type v} (S : Signature.{u, v} V)
    (ρ : List (Letter S)) : Set (GroundTerm S × GroundTerm S) :=
  {p | ∃ σ x y, (σ ++ [.assume (.different x y)]).IsPrefix ρ ∧
    p = (computed S σ x, computed S σ y)}

def evaluate {V : Type v} (S : Signature.{u, v} V) {M : Type w}
    [S.language.Structure M] (t : GroundTerm S) : M :=
  t.realize Empty.elim

inductive Postcondition (V : Type v) where
  | equal : V → V → Postcondition V
  | disj : Postcondition V → Postcondition V → Postcondition V
  | neg : Postcondition V → Postcondition V

def Postcondition.Holds {V : Type v} {M : Type w} (state : V → M) :
    Postcondition V → Prop
  | .equal x y => state x = state y
  | .disj φ ψ => φ.Holds state ∨ ψ.Holds state
  | .neg φ => ¬ φ.Holds state

def Postcondition.firstVariable {V : Type v} : Postcondition V → V
  | .equal x _ => x
  | .disj φ _ => φ.firstVariable
  | .neg φ => φ.firstVariable

/-- **Test of an equality postcondition.** Compile a Boolean equality formula by selecting
its success or failure continuation. -/
def testPostcondition {V : Type v} (S : Signature.{u, v} V) :
    Postcondition V → Program S → Program S → Program S
  | .equal x y, yes, no => .branch (.equal x y) yes no
  | .disj φ ψ, yes, no => testPostcondition S φ yes (testPostcondition S ψ yes no)
  | .neg φ, yes, no => testPostcondition S φ no yes

def violationProgram {V : Type v} (S : Signature.{u, v} V) (s : Program S)
    (φ : Postcondition V) : Program S :=
  .seq s (testPostcondition S (.neg φ) .skip
    (.assume (.different φ.firstVariable φ.firstVariable)))

end UninterpretedPrograms
