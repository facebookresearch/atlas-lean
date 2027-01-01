/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Foundations.Unification.Basic

/-!
# UNIFICATION WITH COMMUTATIVE OPERATORS: definitions

The instances of UNIFICATION WITH COMMUTATIVE OPERATORS, their token encoding and the question.
`CSLibExt.Complexity.NPComplete.UnificationWithCommutativeOperators` describes the problem, credits
its sources and proves that it is NP-complete.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnificationWithCommutativeOperators

open Cslib.Unification

/-- Equality modulo commutativity of `+` (`Term.node`): `e ≡ f` if `e = f`, or
`e = (a + b)`, `f = (c + d)` and either `a ≡ c` and `b ≡ d`, or `a ≡ d` and `b ≡ c`. -/
inductive CommEquiv {C : Type} : Term C → Term C → Prop where
  /-- `e ≡ e`. -/
  | refl (e : Term C) : CommEquiv e e
  /-- `(a + b) ≡ (c + d)` when `a ≡ c` and `b ≡ d`. -/
  | node {a b c d : Term C} : CommEquiv a c → CommEquiv b d →
      CommEquiv (.node a b) (.node c d)
  /-- `(a + b) ≡ (c + d)` when `a ≡ d` and `b ≡ c`. -/
  | swap {a b c d : Term C} : CommEquiv a d → CommEquiv b c →
      CommEquiv (.node a b) (.node c d)

/-- The prefix token list of an expression: `(0, v)` for the variable `v`, `(1, c)` for the
constant `c`, and `(2, 0)` for `+` followed by the tokens of its two operands. -/
def tokens {k : ℕ} : Term (Fin k) → List (ℕ × ℕ)
  | .var v => [(0, v)]
  | .const c => [(1, c.val)]
  | .node l r => (2, 0) :: (tokens l ++ tokens r)

/-- An instance: numbers `|V|` and `|C|` and a list of pairs of raw token lists, read as the
prefix encodings of the expression pairs `(eᵢ, fᵢ)` over the variables `0, ..., |V| - 1` and
the constants `Fin |C|`. A token list may be empty or fail to parse. Each token list represents
an expression only if it parses, and a pair of lists represents an expression pair only if
both sides parse. Successful parsing and the variable and constant bounds belong to
`WellFormed`. -/
abbrev UnificationWithCommutativeOperatorsInstance :=
  ℕ × ℕ × List (List (ℕ × ℕ) × List (ℕ × ℕ))

/-- The pairs of expressions whose token lists are those of the instance. -/
def Pairs (i : UnificationWithCommutativeOperatorsInstance)
    (es : List (Term (Fin i.2.1) × Term (Fin i.2.1))) : Prop :=
  es.map (fun p => (tokens p.1, tokens p.2)) = i.2.2

/-- Well-formedness of an instance: the token lists are those of expressions over the
constants `Fin |C|`, and every variable token `(0, v)` names a variable `v < |V|`. -/
def WellFormed (i : UnificationWithCommutativeOperatorsInstance) : Prop :=
  (∃ es, Pairs i es) ∧ ∀ p ∈ i.2.2, ∀ t ∈ p.1 ++ p.2, t.1 = 0 → t.2 < i.1

/-- Some assignment `I` of a variable-free expression to each variable `v < |V|` makes
`I(eᵢ) ≡ I(fᵢ)` for every pair. -/
def UnificationWithCommutativeOperatorsFeasible
    (i : UnificationWithCommutativeOperatorsInstance) : Prop :=
  ∃ es, Pairs i es ∧ ∃ I : Subst (Fin i.2.1), (∀ v < i.1, (I v).vars = ∅) ∧
    ∀ p ∈ es, CommEquiv (p.1.subst I) (p.2.subst I)

open Classical in
/-- UNIFICATION WITH COMMUTATIVE OPERATORS as a decision problem over bitstrings. -/
noncomputable def unificationWithCommutativeOperatorsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := UnificationWithCommutativeOperatorsInstance) x with
  | some i => decide (WellFormed i ∧ UnificationWithCommutativeOperatorsFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.UnificationWithCommutativeOperators
