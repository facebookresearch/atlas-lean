/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.FirstOrder.Syntax

/-!
# Spector's Hilbert system for intuitionistic predicate logic

The formulas have primitive conjunction, disjunction and existential quantification.
Their translation to Mathlib's first-order syntax is used to read off free variables
and compare substitutions. Deduction acts on the original formulas.
-/

@[expose] public section

set_option autoImplicit false

universe u v

namespace Cslib.Logic.FOL.Spector

open FirstOrder
open FirstOrder.Language (BoundedFormula Term)

/-- Intuitionistic formulas of a one-sorted language `L` at depth `n`. Atoms apply
relation symbols to tuples of terms of the prescribed arity. Free variables are natural
numbers and bound variables are levels in `Fin n`, starting from zero at the outermost
binder. Renaming a bound variable thus leaves the formula unchanged.

Source: [A. S. Troelstra (ed.), *Metamathematical Investigation of Intuitionistic
Arithmetic and Analysis* (second, corrected edition, ch. I, §1, 1.1.2–1.1.3,
pp. 1–4)][troelstra1993metamathematical] (not read; unverified). -/
inductive Formula (L : Language.{u, v}) : ℕ → Type (max u v)
  | rel {n k : ℕ} (r : L.Relations k) (ts : Fin k → L.Term (ℕ ⊕ Fin n)) : Formula L n
  | falsum {n : ℕ} : Formula L n
  | imp {n : ℕ} (A B : Formula L n) : Formula L n
  | and {n : ℕ} (A B : Formula L n) : Formula L n
  | or {n : ℕ} (A B : Formula L n) : Formula L n
  | all {n : ℕ} (A : Formula L (n + 1)) : Formula L n
  | ex {n : ℕ} (A : Formula L (n + 1)) : Formula L n

variable {L : Language.{u, v}} {n : ℕ}

namespace Formula

/-- Negation abbreviates implication to absurdity.

Source: [A. S. Troelstra (ed.), *Metamathematical Investigation of Intuitionistic
Arithmetic and Analysis* (second, corrected edition, ch. I, §1, 1.1.2–1.1.3,
pp. 1–4)][troelstra1993metamathematical] (not read; unverified). -/
def not (A : Formula L n) : Formula L n := A.imp .falsum

/-- Equivalence abbreviates the conjunction of the two implications.

Source: [A. S. Troelstra (ed.), *Metamathematical Investigation of Intuitionistic
Arithmetic and Analysis* (second, corrected edition, ch. I, §1, 1.1.2–1.1.3,
pp. 1–4)][troelstra1993metamathematical] (not read; unverified). -/
def iff (A B : Formula L n) : Formula L n := (A.imp B).and (B.imp A)

/-- Bind the free occurrences of `x` at a new outermost level, shifting the
existing levels up by one under every inner quantifier.

Source: [A. S. Troelstra (ed.), *Metamathematical Investigation of Intuitionistic
Arithmetic and Analysis* (second, corrected edition, ch. I, §1, 1.1.2–1.1.3,
pp. 1–4)][troelstra1993metamathematical] (not read; unverified). -/
def bind (x : ℕ) : {n : ℕ} → Formula L n → Formula L (n + 1)
  | _, .rel r ts => .rel r fun i => (ts i).relabel
      (Sum.elim (fun y => if y = x then .inr 0 else .inl y) (fun j => .inr j.succ))
  | _, .falsum => .falsum
  | _, .imp A B => .imp (A.bind x) (B.bind x)
  | _, .and A B => .and (A.bind x) (B.bind x)
  | _, .or A B => .or (A.bind x) (B.bind x)
  | _, .all A => .all (A.bind x)
  | _, .ex A => .ex (A.bind x)

/-- Substitute an `L`-term `t` for the free occurrences of `x`. All variables of
`t` retain their free tag, so no binder can capture them.

Source: [A. S. Troelstra (ed.), *Metamathematical Investigation of Intuitionistic
Arithmetic and Analysis* (second, corrected edition, ch. I, §1, 1.1.2–1.1.3,
pp. 1–4)][troelstra1993metamathematical] (not read; unverified). -/
def subst (x : ℕ) (t : L.Term ℕ) : {n : ℕ} → Formula L n → Formula L n
  | _, .rel r ts => .rel r fun i => (ts i).subst (Sum.elim
      (fun y => (if y = x then t else Term.var y).relabel Sum.inl) (Term.var ∘ Sum.inr))
  | _, .falsum => .falsum
  | _, .imp A B => .imp (A.subst x t) (B.subst x t)
  | _, .and A B => .and (A.subst x t) (B.subst x t)
  | _, .or A B => .or (A.subst x t) (B.subst x t)
  | _, .all A => .all (A.subst x t)
  | _, .ex A => .ex (A.subst x t)

/-- Translate to `BoundedFormula` using its classical encodings of conjunction,
disjunction and existence. These expansions preserve every free occurrence and
introduce no new variables, so `freeVarFinset` gives the variable test for Q1 and Q4. -/
def toBoundedFormula : {n : ℕ} → Formula L n → L.BoundedFormula ℕ n
  | _, .rel r ts => .rel r ts
  | _, .falsum => .falsum
  | _, .imp A B => .imp A.toBoundedFormula B.toBoundedFormula
  | _, .and A B => A.toBoundedFormula ⊓ B.toBoundedFormula
  | _, .or A B => A.toBoundedFormula ⊔ B.toBoundedFormula
  | _, .all A => .all A.toBoundedFormula
  | _, .ex A => A.toBoundedFormula.ex

/-- Negation translates to `BoundedFormula.not`. -/
theorem toBoundedFormula_not (A : Formula L n) :
    A.not.toBoundedFormula = A.toBoundedFormula.not := rfl

/-- Equivalence translates to `BoundedFormula.iff`. -/
theorem toBoundedFormula_iff (A B : Formula L n) :
    (A.iff B).toBoundedFormula = A.toBoundedFormula.iff B.toBoundedFormula := rfl

private theorem instantiateTerm_bind (x : ℕ) (t : L.Term ℕ) (s : L.Term (ℕ ⊕ Fin n)) :
    instantiateTerm (m := n) t (s.relabel
      (Sum.elim (fun y => if y = x then .inr 0 else .inl y) (fun j => .inr j.succ))) =
      s.subst (Sum.elim (fun y => (if y = x then t else Term.var y).relabel Sum.inl)
        (Term.var ∘ Sum.inr)) := by
  induction s with
  | var a =>
    rcases a with y | j
    · by_cases h : y = x <;> simp [Term.relabel, Term.subst, h]
    · rfl
  | func f ts ih =>
    simp only [Term.relabel, instantiateTerm_func, Term.subst]
    exact congrArg _ (funext ih)

/-- Instantiating the new outer level of the translated body with `FOL.instantiate`
agrees with substituting `t` for `x` before translation, at every depth. -/
theorem instantiate_toBoundedFormula_bind (x : ℕ) (t : L.Term ℕ) (A : Formula L n) :
    instantiate t (A.bind x).toBoundedFormula = (A.subst x t).toBoundedFormula := by
  induction A <;> simp only [bind, subst, toBoundedFormula, BoundedFormula.ex,
    Min.min, Max.max,
    instantiate_rel, instantiate_falsum, instantiate_imp, instantiate_not, instantiate_all,
    instantiateTerm_bind, *]

/-- Substitution translates to `BoundedFormula.subst` with the single replacement
of `x` by `t` and all other free variables fixed. -/
theorem toBoundedFormula_subst (x : ℕ) (t : L.Term ℕ) (A : Formula L n) :
    (A.subst x t).toBoundedFormula =
      A.toBoundedFormula.subst (fun y => if y = x then t else Term.var y) := by
  induction A <;> simp only [subst, toBoundedFormula, BoundedFormula.ex, BoundedFormula.not,
    Min.min, Max.max, BoundedFormula.subst, BoundedFormula.mapTermRel, *] <;> rfl

end Formula

/-- Spector's Hilbert system for intuitionistic predicate logic. For arbitrary sets
of axioms `T` and assumptions `Γ`, either possibly empty, `Derivable T Γ A` means that
a finite deduction tree ends in `A`. Its leaves are members of either set or instances
of the logical axioms.

* PL1 gives identity, PL2 modus ponens and PL3 transitivity of implication.
* PL4 gives both projections from a conjunction and both injections into a disjunction.
  PL5 combines implications with a common consequent by cases. PL6 combines implications
  with a common antecedent by conjoining their conclusions.
* PL7 takes an implication from a conjunction to its curried form, PL8 reverses this,
  and PL9 gives an implication from absurdity to any formula.
* Q1 generalizes the consequent of `B → A` universally. Q4 quantifies the antecedent
  of `A → B` existentially. In each case `x` must be absent from the free variables of
  `B` and of every assumption used in the premise. The premise retains all of `T`.
* Q2 gives the implication from a universal formula to any term instance and Q3 the
  implication from any term instance to the existential formula.

The attribution to C. Spector (1962) is indirect (not read; unverified).

Source: [A. S. Troelstra (ed.), *Metamathematical Investigation of Intuitionistic
Arithmetic and Analysis* (second, corrected edition, ch. I, §1, 1.1.2–1.1.3, pp. 1–4,
1.1.5, p. 4, and 1.1.12, p. 13)][troelstra1993metamathematical] (not read; unverified). -/
inductive Derivable (T : Set (Formula L 0)) : Set (Formula L 0) → Formula L 0 → Prop
  /-- Use a non-logical axiom. -/
  | theory {Γ A} : A ∈ T → Derivable T Γ A
  /-- Use an assumption. -/
  | assumption {Γ A} : A ∈ Γ → Derivable T Γ A
  /-- Identity. -/
  | pl1 {Γ A} : Derivable T Γ (.imp A A)
  /-- Modus ponens. -/
  | pl2 {Γ A B} : Derivable T Γ A → Derivable T Γ (.imp A B) → Derivable T Γ B
  /-- Transitivity of implication. -/
  | pl3 {Γ A B C} : Derivable T Γ (.imp A B) → Derivable T Γ (.imp B C) →
      Derivable T Γ (.imp A C)
  /-- Project the left conjunct. -/
  | pl4a {Γ A B} : Derivable T Γ (.imp (.and A B) A)
  /-- Project the right conjunct. -/
  | pl4b {Γ A B} : Derivable T Γ (.imp (.and A B) B)
  /-- Inject the left disjunct. -/
  | pl4c {Γ A B} : Derivable T Γ (.imp A (.or A B))
  /-- Inject the right disjunct. -/
  | pl4d {Γ A B} : Derivable T Γ (.imp B (.or A B))
  /-- Reason by cases on a disjunction. -/
  | pl5 {Γ A B C} : Derivable T Γ (.imp A C) → Derivable T Γ (.imp B C) →
      Derivable T Γ (.imp (.or A B) C)
  /-- Combine two conclusions by conjunction. -/
  | pl6 {Γ A B C} : Derivable T Γ (.imp A B) → Derivable T Γ (.imp A C) →
      Derivable T Γ (.imp A (.and B C))
  /-- Curry an implication. -/
  | pl7 {Γ A B C} : Derivable T Γ (.imp (.and A B) C) → Derivable T Γ (.imp A (.imp B C))
  /-- Uncurry an implication. -/
  | pl8 {Γ A B C} : Derivable T Γ (.imp A (.imp B C)) → Derivable T Γ (.imp (.and A B) C)
  /-- Absurdity implies every formula. -/
  | pl9 {Γ A} : Derivable T Γ (.imp .falsum A)
  /-- Generalize on the right, restricting only the available assumptions. -/
  | q1 {Γ x A B} : x ∉ B.toBoundedFormula.freeVarFinset →
      Derivable T {p ∈ Γ | x ∉ p.toBoundedFormula.freeVarFinset} (.imp B A) →
      Derivable T Γ (.imp B (.all (A.bind x)))
  /-- Instantiate a universal formula. -/
  | q2 {Γ} (x : ℕ) (A : Formula L 0) (t : L.Term ℕ) :
      Derivable T Γ (.imp (.all (A.bind x)) (A.subst x t))
  /-- Introduce an existential formula from an instance. -/
  | q3 {Γ} (x : ℕ) (A : Formula L 0) (t : L.Term ℕ) :
      Derivable T Γ (.imp (A.subst x t) (.ex (A.bind x)))
  /-- Generalize on the left, restricting only the available assumptions. -/
  | q4 {Γ x A B} : x ∉ B.toBoundedFormula.freeVarFinset →
      Derivable T {p ∈ Γ | x ∉ p.toBoundedFormula.freeVarFinset} (.imp A B) →
      Derivable T Γ (.imp (.ex (A.bind x)) B)

end Cslib.Logic.FOL.Spector
