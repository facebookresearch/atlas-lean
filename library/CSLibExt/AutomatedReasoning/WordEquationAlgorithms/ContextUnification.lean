/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Notation

/-!
# Context unification

The decision problem of context unification: given a finite ranked signature
`Sig` containing a constant and a context equation `u = v` between first-order
terms with context variables, decide whether it has a solution. A solution
assigns a ground term over `Sig` to each first-order variable and a ground
context over `Sig` to each context variable so that both sides evaluate to the
same ground term.

The decision problem is the predicate `Solvable`: its yes-instances are the
context equations that have a solution.

## References

* A. Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255
  (2014), read as arXiv:1310.4367v2, Definitions 1–3 (Section 3).
-/

universe u v w

@[expose] public section

namespace Cslib.AutomatedReasoning.ContextUnification

/-- **Ground terms.** Ground terms over a ranked signature: a symbol applied to one child term per
argument position. -/
inductive GTerm (Sig : Type u) (arity : Sig → ℕ) : Type u where
  /-- A symbol `f` applied to its `arity f` children. -/
  | app : (f : Sig) → (Fin (arity f) → GTerm Sig arity) → GTerm Sig arity

-- The arity function on `Option Sig`, where `none` is the hole `Ω` of arity
-- `0` and `some f` keeps the arity of `f`.
def holeArity {Sig : Type u} (arity : Sig → ℕ) : Option Sig → ℕ
  | none => 0
  | some f => arity f

/-- **Terms with holes.** Ground terms over `Sig` with holes: ground terms over `Option Sig`, where
`none` is the hole `Ω`. -/
def HoleTerm (Sig : Type u) (arity : Sig → ℕ) : Type u :=
  GTerm (Option Sig) (holeArity arity)

-- The arity function on `Sig ⊕ V ⊕ C`: symbols of `Sig` keep their arity,
-- first-order variables have arity `0` and context variables have arity `1`.
def extArity {Sig : Type u} {V : Type v} {C : Type w} (arity : Sig → ℕ) :
    Sig ⊕ V ⊕ C → ℕ
  | Sum.inl f => arity f
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 1

/-- **Terms.** Terms: ground terms over `Sig ⊕ V ⊕ C` with the extended arities, where `V` is the
type of first-order variables and `C` the type of context variables. -/
def Term (Sig : Type u) (arity : Sig → ℕ) (V : Type v) (C : Type w) :=
  GTerm (Sig ⊕ V ⊕ C) (extArity arity)

/-- **Number of holes.** The number of occurrences of the hole `Ω` in a term with holes. -/
def holeCount (Sig : Type u) (arity : Sig → ℕ) : HoleTerm Sig arity → ℕ
  | .app none _ => 1
  | .app (some _) ts => (List.ofFn fun i => holeCount Sig arity (ts i)).sum

/-- **Ground contexts.** A ground context: a term with holes containing exactly one occurrence of
the hole `Ω`. -/
def GroundContext (Sig : Type u) (arity : Sig → ℕ) :=
  { t : HoleTerm Sig arity // holeCount Sig arity t = 1 }

/-- **Empty context.** The empty ground context `Ω`. -/
def emptyContext (Sig : Type u) (arity : Sig → ℕ) : GroundContext Sig arity :=
  ⟨GTerm.app none (fun i => Fin.elim0 i), rfl⟩

/-- **Composition of terms with holes.** Composition of a term with holes with another one: `s`
with every occurrence of the hole `Ω` replaced by `t`. When `s` is a ground context, which has
exactly one hole, this is the composition `st` of the context `s` with `t`. -/
def plug (Sig : Type u) (arity : Sig → ℕ) :
    HoleTerm Sig arity → HoleTerm Sig arity → HoleTerm Sig arity
  | .app none _, t => t
  | .app (some f) ss, t => .app (some f) fun i => plug Sig arity (ss i) t

/-- **Filling the holes with a ground term.** Composition of a term with holes with a ground term,
as a ground term: `Ω` is replaced by `t` throughout. -/
def plugTerm (Sig : Type u) (arity : Sig → ℕ) :
    HoleTerm Sig arity → GTerm Sig arity → GTerm Sig arity
  | .app none _, t => t
  | .app (some f) ss, t => .app f fun i => plugTerm Sig arity (ss i) t

/-- **Size of a ground term.** The size of a ground term: the number of symbol occurrences. -/
def termSize (Sig : Type u) (arity : Sig → ℕ) : GTerm Sig arity → ℕ
  | .app _ ts => 1 + (List.ofFn fun i => termSize Sig arity (ts i)).sum

/-- **Context equations.** A context equation `u = v` between two terms, as an ordered pair. -/
def Equation (Sig : Type u) (arity : Sig → ℕ) (V : Type v) (C : Type w) :=
  Term Sig arity V C × Term Sig arity V C

/-- **Substitutions.** A substitution: a ground term over `Sig` for each first-order variable and a
ground context over `Sig` for each context variable. -/
def Subst (Sig : Type u) (arity : Sig → ℕ) (V : Type v) (C : Type w) :=
  (V → GTerm Sig arity) × (C → GroundContext Sig arity)

/-- **Applying a substitution.** Applying a substitution to a term. Constants and symbols of `Sig`
are fixed pointwise, a first-order variable takes its assigned term, and a context variable applied
to a term composes its assigned context with the value of the term. -/
def applySubst (Sig : Type u) (arity : Sig → ℕ) (V : Type v) (C : Type w)
    (σ : Subst Sig arity V C) : Term Sig arity V C → GTerm Sig arity
  | .app (Sum.inl f) ts => .app f fun i => applySubst Sig arity V C σ (ts i)
  | .app (Sum.inr (Sum.inl x)) _ => σ.1 x
  | .app (Sum.inr (Sum.inr X)) ts =>
      plugTerm Sig arity (σ.2 X).1
        (applySubst Sig arity V C σ (ts ⟨0, by simp [extArity]⟩))

-- The context variables occurring in a term, with repetitions.
def cvarsOf (Sig : Type u) (arity : Sig → ℕ) (V : Type v) (C : Type w) :
    Term Sig arity V C → List C
  | .app (Sum.inl _) ts =>
      (List.ofFn fun i => cvarsOf Sig arity V C (ts i)).flatten
  | .app (Sum.inr (Sum.inl _)) _ => []
  | .app (Sum.inr (Sum.inr X)) ts =>
      X :: (List.ofFn fun i => cvarsOf Sig arity V C (ts i)).flatten

/-- **Solutions of a context equation.** A solution of a context equation `e = (u, v)`: a
substitution whose values on the two sides are equal. -/
def IsSolution (Sig : Type u) (arity : Sig → ℕ) (V : Type v) (C : Type w)
    (σ : Subst Sig arity V C) (e : Equation Sig arity V C) : Prop :=
  applySubst Sig arity V C σ e.1 = applySubst Sig arity V C σ e.2

/-- **Nonempty solutions.** A nonempty solution: a solution (`IsSolution`) assigning a context
different from the empty context `Ω` to every context variable occurring in the equation. -/
def IsNonempty (Sig : Type u) (arity : Sig → ℕ) (V : Type v) (C : Type w)
    (σ : Subst Sig arity V C) (e : Equation Sig arity V C) : Prop :=
  IsSolution Sig arity V C σ e ∧
    ∀ X : C, X ∈ cvarsOf Sig arity V C e.1 ∨ X ∈ cvarsOf Sig arity V C e.2 →
      σ.2 X ≠ emptyContext Sig arity

/-- **Size-minimal solutions.** A size-minimal solution: a solution whose value on the left-hand
side is of minimal size among all solutions. -/
def IsSizeMinimal (Sig : Type u) (arity : Sig → ℕ) (V : Type v) (C : Type w)
    (σ : Subst Sig arity V C) (e : Equation Sig arity V C) : Prop :=
  IsSolution Sig arity V C σ e ∧ ∀ σ' : Subst Sig arity V C,
    IsSolution Sig arity V C σ' e →
      termSize Sig arity (applySubst Sig arity V C σ e.1) ≤
        termSize Sig arity (applySubst Sig arity V C σ' e.1)

/-- **Context unification.** Let `Sig` be a finite ranked signature containing a
constant, with first-order variables `V` and context variables `C`. Context
unification is the decision problem: given a context equation `u = v`, decide
whether it has a solution, that is, whether some substitution assigning ground
terms to first-order variables and ground contexts to context variables sends
both sides to the same ground term. `Solvable Sig arity V C` is the set of its
yes-instances: the context equations that have a solution. The predicate itself
needs neither finiteness nor a constant.

Source: A. Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573,
244–255 (2014), read as arXiv:1310.4367v2, Definitions 1–3 (Section 3,
"Context unification"); A. Jeż, "Solving Word Equations (And Other
Unification Problems) by Recompression (Invited Talk)", CSL 2020, LIPIcs 152,
Article 3 (2020), Section 3 ("Similar applications"). -/
def Solvable (Sig : Type u) (arity : Sig → ℕ) (V : Type v) (C : Type w)
    (e : Equation Sig arity V C) : Prop :=
  ∃ σ : Subst Sig arity V C, IsSolution Sig arity V C σ e

end Cslib.AutomatedReasoning.ContextUnification
