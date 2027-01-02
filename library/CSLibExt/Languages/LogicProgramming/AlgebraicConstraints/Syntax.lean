/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Logics.Propositional.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Set.Lattice.Bounded

/-!
# Answer set programs with algebraic constraints

This file defines the syntax of ASP(AC) programs. A program is a set of rules
`A ← B₁, …, Bₖ, ¬C₁, …, ¬Cₘ` whose conditions are atoms or algebraic constraints `t ∼ α`. Such a
constraint compares `t`, a value of a semiring or a variable ranging in its carrier, with a weighted
formula `α` over that semiring.

Everything is relative to a `Signature`: finitely many semirings, each with a strict total order,
whose carriers are subsets of one domain; predicate symbols with their arities; and variables with
their sorts. Ordinary formulas inside weighted formulas are CSLib's propositional formulas
(`Cslib.Logic.PL.Proposition`) over the atoms of the signature, in which `¬F` abbreviates `F → ⊥`.

## Main definitions

- `Signature`, `Signature.range`: the semirings, predicates and sorted variables, and the set of
  values of a variable.
- `Atom`, `WeightedFormula`, `AlgebraicConstraint`, `Condition`: the conditions of a rule.
- `RuleShape`, `Rule`: a head with two lists of body conditions, and the requirement that each
  variable has exactly the sort its occurrences ask for.
- `RuleShape.localVars`, `RuleShape.globalVars`: the variables that occur only inside weighted
  formulas, and the others.
- `Program`, `Program.IsGround`: sets of rules, and those without variables.

## References

- [T. Eiter and R. Kiesel, *ASP(AC): Answer Set Programming with Algebraic Constraints*
  (pp. 897–900, equation (1) and Definitions 3, 4, 7 and 9–11, for syntax, sorts and scope; p. 907,
  proof of Theorem 23(ii), for the notation of denials)][eiter2020aspac] (not read; unverified)
-/

@[expose] public section

namespace Cslib.LogicProgramming.AlgebraicConstraints

universe u v w

/-- **Signature with semirings.** The data over which ASP(AC) programs are written: a domain $D$;
semirings $\mathcal R_1, \dots, \mathcal R_n$, indexed here by $0, \dots, n - 1$, whose carriers
$R_i$ are subsets of $D$, each with a strict total order; predicate symbols, each with an arity; and
variables $x$, each with a sort $s(x)$, a set of indices of semirings.

Multiplication need not be commutative, and the order need not be compatible with the operations.
The carriers may overlap, and an element in two of them may behave differently in each. -/
structure Signature where
  /-- The domain $D$. -/
  Domain : Type u
  /-- The number $n$ of semirings. -/
  numSemirings : ℕ
  /-- The carrier $R_i \subseteq D$ of each semiring. -/
  carrier : Fin numSemirings → Set Domain
  /-- The operations $\oplus$ and $\otimes$ of each semiring, written `+` and `*`, with their
  identities `0` and `1`. -/
  semiring (i : Fin numSemirings) : Semiring (carrier i)
  /-- The strict order on each carrier. -/
  lt (i : Fin numSemirings) : carrier i → carrier i → Prop
  /-- Each of these orders is a strict total order. -/
  isStrictTotalOrder (i : Fin numSemirings) : IsStrictTotalOrder (carrier i) (lt i)
  /-- The predicate symbols of each arity. -/
  Pred : ℕ → Type v
  /-- The variables. -/
  Var : Type w
  /-- The sort $s(x)$ of a variable $x$. -/
  sort : Var → Set (Fin numSemirings)

attribute [instance] Signature.semiring Signature.isStrictTotalOrder

/-- **Range of a variable.** A variable $x$ of sort $s(x)$ ranges over
$\bigcap_{i \in s(x)} R_i$. The empty intersection is the whole domain $D$. -/
def Signature.range (S : Signature.{u, v, w}) (x : S.Var) : Set S.Domain :=
  ⋂ i ∈ S.sort x, S.carrier i

/-- If the sort of a variable $x$ contains $i$, then the range of $x$ is contained in the carrier
$R_i$. -/
theorem Signature.range_subset_carrier (S : Signature.{u, v, w}) {x : S.Var}
    {i : Fin S.numSemirings} (hi : i ∈ S.sort x) : S.range x ⊆ S.carrier i :=
  Set.biInter_subset_of_mem hi

/-- **Atom.** A predicate symbol of arity $k$ applied to a $k$-tuple of domain elements and
variables. -/
structure Atom (S : Signature.{u, v, w}) where
  /-- The number of arguments. -/
  arity : ℕ
  /-- The predicate symbol. -/
  pred : S.Pred arity
  /-- The arguments, in order: domain elements (`Sum.inl`) or variables (`Sum.inr`). -/
  args : Fin arity → S.Domain ⊕ S.Var

/-- The variables among the arguments of an atom. -/
def Atom.vars {S : Signature.{u, v, w}} (a : Atom S) : Set S.Var :=
  {x | ∃ j, a.args j = Sum.inr x}

/-- **Value term.** A term standing for a value of the semiring $\mathcal R_i$: an element of its
carrier, or a variable whose sort contains $i$ and which therefore ranges in the carrier. -/
inductive ValueTerm (S : Signature.{u, v, w}) (i : Fin S.numSemirings) where
  /-- An element of the carrier. -/
  | const (a : S.carrier i)
  /-- A variable ranging in the carrier. -/
  | var (x : S.Var) (hx : i ∈ S.sort x)

/-- The variable of a value term, if it is one. -/
def ValueTerm.vars {S : Signature.{u, v, w}} {i : Fin S.numSemirings} : ValueTerm S i → Set S.Var
  | .const _ => ∅
  | .var x _ => {x}

/-- The variables occurring in an ordinary formula, that is, in one of its atoms. -/
def formulaVars {S : Signature.{u, v, w}} : Logic.PL.Proposition (Atom S) → Set S.Var
  | .atom a => a.vars
  | .falsum => ∅
  | .and F G | .or F G | .imp F G => formulaVars F ∪ formulaVars G

/-- **Weighted formula.** The weighted formulas over a semiring $\mathcal R_i$ are built from
semiring values, variables ranging in the carrier and ordinary formulas by the sum $\oplus$, the
product $\otimes$ and the weighted implication $\to_{\mathcal R_i}$. The ordinary formulas are built
from atoms and $\bot$ by $\land$, $\lor$ and $\to$, with $\neg F$ standing for $F \to \bot$.

The additive inverse $-\alpha$ is allowed only if every element of the semiring has an additive
inverse, and the multiplicative inverse $\alpha^{-1}$ only if every nonzero element has a two-sided
multiplicative inverse. There are no quantifiers, and no constraint occurs inside a weighted
formula. -/
inductive WeightedFormula (S : Signature.{u, v, w}) (i : Fin S.numSemirings) where
  /-- A semiring value or a variable ranging in the carrier. -/
  | value (t : ValueTerm S i)
  /-- An ordinary formula. -/
  | formula (F : Logic.PL.Proposition (Atom S))
  /-- The sum $\alpha \oplus \beta$. -/
  | add (α β : WeightedFormula S i)
  /-- The product $\alpha \otimes \beta$. -/
  | mul (α β : WeightedFormula S i)
  /-- The weighted implication $\alpha \to_{\mathcal R_i} \beta$. -/
  | imp (α β : WeightedFormula S i)
  /-- The additive inverse $-\alpha$, when every element has one. -/
  | neg (h : ∀ a : S.carrier i, IsAddUnit a) (α : WeightedFormula S i)
  /-- The multiplicative inverse $\alpha^{-1}$, when every nonzero element has one. -/
  | inv (h : ∀ a : S.carrier i, a ≠ 0 → IsUnit a) (α : WeightedFormula S i)

namespace WeightedFormula

variable {S : Signature.{u, v, w}} {i : Fin S.numSemirings}

/-- The variables that occur in a weighted formula as a semiring value, rather than as an argument
of a predicate. -/
def valueVars : WeightedFormula S i → Set S.Var
  | value t => t.vars
  | formula _ => ∅
  | add α β | mul α β | imp α β => α.valueVars ∪ β.valueVars
  | neg _ α | inv _ α => α.valueVars

/-- All variables that occur in a weighted formula, as a semiring value or as an argument of a
predicate. -/
def vars : WeightedFormula S i → Set S.Var
  | value t => t.vars
  | formula F => formulaVars F
  | add α β | mul α β | imp α β => α.vars ∪ β.vars
  | neg _ α | inv _ α => α.vars

end WeightedFormula

/-- The five basic comparison symbols $<$, $\le$, $=$, $\ge$ and $>$. -/
inductive BasicComparison where
  /-- The symbol $<$. -/
  | lt
  /-- The symbol $\le$. -/
  | le
  /-- The symbol $=$. -/
  | eq
  /-- The symbol $\ge$. -/
  | ge
  /-- The symbol $>$. -/
  | gt

/-- The relation a basic comparison symbol denotes for a strict order $r$: here $a \le b$ means
that $a$ is below $b$ or equal to it, and $\ge$ and $>$ are the converses of $\le$ and $<$. -/
def BasicComparison.Rel {R : Type*} (r : R → R → Prop) : BasicComparison → R → R → Prop
  | lt, a, b => r a b
  | le, a, b => r a b ∨ a = b
  | eq, a, b => a = b
  | ge, a, b => r b a ∨ a = b
  | gt, a, b => r b a

/-- **Comparison symbol.** One of $<$, $\le$, $=$, $\ge$ and $>$, or the complement of one of
these. -/
inductive Comparison where
  /-- One of the five basic relations. -/
  | basic (c : BasicComparison)
  /-- The complement of one of the five basic relations. -/
  | compl (c : BasicComparison)

/-- The relation a comparison symbol denotes for a strict order $r$. The complement of a basic
relation holds exactly when that relation fails. -/
def Comparison.Rel {R : Type*} (r : R → R → Prop) : Comparison → R → R → Prop
  | basic c, a, b => c.Rel r a b
  | compl c, a, b => ¬ c.Rel r a b

/-- **Algebraic constraint.** An expression $t \sim_{\mathcal R_i} \alpha$ that compares a term
$t$, a value of the semiring $\mathcal R_i$ or a variable ranging in its carrier, with a weighted
formula $\alpha$ over the same semiring. The symbol $\sim$ is one of $<$, $\le$, $=$, $\ge$ and $>$
or the complement of one of these. -/
structure AlgebraicConstraint (S : Signature.{u, v, w}) where
  /-- The index $i$ of the semiring. -/
  index : Fin S.numSemirings
  /-- The term $t$. -/
  term : ValueTerm S index
  /-- The comparison symbol $\sim$. -/
  comparison : Comparison
  /-- The weighted formula $\alpha$. -/
  weight : WeightedFormula S index

/-- **Condition of a rule.** An atom or an algebraic constraint. -/
inductive Condition (S : Signature.{u, v, w}) where
  /-- An atom. -/
  | atom (a : Atom S)
  /-- An algebraic constraint. -/
  | constraint (c : AlgebraicConstraint S)

namespace Condition

variable {S : Signature.{u, v, w}}

/-- The variables that occur in a condition outside weighted formulas: those of an atom, or that of
the term $t$ of a constraint $t \sim \alpha$. -/
def outerVars : Condition S → Set S.Var
  | atom a => a.vars
  | constraint c => c.term.vars

/-- The variables that occur in a condition inside a weighted formula: none for an atom, and those
of $\alpha$ for a constraint $t \sim \alpha$. -/
def weightVars : Condition S → Set S.Var
  | atom _ => ∅
  | constraint c => c.weight.vars

/-- The indices $i$ for which a variable $x$ stands for a value of the semiring $\mathcal R_i$ in a
condition. An atom gives none. A constraint $t \sim_{\mathcal R_i} \alpha$ gives $i$ if $t$ is $x$
or if $x$ occurs in $\alpha$ as a semiring value. Occurrences of $x$ as an argument of a predicate
do not count. -/
def valueSort (x : S.Var) : Condition S → Set (Fin S.numSemirings)
  | atom _ => ∅
  | constraint c => {i | c.index = i ∧ (x ∈ c.term.vars ∨ x ∈ c.weight.valueVars)}

end Condition

/-- **Shape of a rule.** The parts of a rule
$A \leftarrow B_1, \dots, B_k, \neg C_1, \dots, \neg C_m$: its head $A$, and the lists of its
positive conditions $B_j$ and of its negated conditions $C_j$, either of which can be empty. Each of
$A, B_j, C_j$ is an atom or an algebraic constraint, except that the head $\bot$ of a denial is
represented by `none`. No condition is imposed on the sorts of the variables; see `Rule`. -/
structure RuleShape (S : Signature.{u, v, w}) where
  /-- The head $A$, or `none` for the head $\bot$ of a denial. -/
  head : Option (Condition S)
  /-- The positive body conditions $B_1, \dots, B_k$. -/
  pos : List (Condition S)
  /-- The conditions $C_1, \dots, C_m$ that are negated in the body. -/
  neg : List (Condition S)

namespace RuleShape

variable {S : Signature.{u, v, w}}

/-- The conditions of a rule: its head, unless this is $\bot$, and its positive and negated body
conditions. -/
def conditions (r : RuleShape S) : Set (Condition S) :=
  {c | r.head = some c ∨ c ∈ r.pos ∨ c ∈ r.neg}

/-- The variables that occur in a rule outside weighted formulas. -/
def outerVars (r : RuleShape S) : Set S.Var :=
  ⋃ c ∈ r.conditions, c.outerVars

/-- All variables that occur in a rule, outside or inside weighted formulas. -/
def vars (r : RuleShape S) : Set S.Var :=
  r.outerVars ∪ ⋃ c ∈ r.conditions, c.weightVars

/-- **Local variables.** A variable is local to a rule if it occurs there and all its occurrences
there are inside weighted formulas. -/
def localVars (r : RuleShape S) : Set S.Var :=
  {x ∈ r.vars | x ∉ r.outerVars}

/-- **Global variables.** A variable is global to a rule if it occurs there and is not local to the
rule. -/
def globalVars (r : RuleShape S) : Set S.Var :=
  r.vars \ r.localVars

/-- The global variables of a rule are those with an occurrence outside weighted formulas. -/
theorem globalVars_eq_outerVars (r : RuleShape S) : r.globalVars = r.outerVars := by
  ext x
  simp only [globalVars, localVars, vars, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq]
  tauto

/-- The indices $i$ for which a variable $x$ stands for a value of the semiring $\mathcal R_i$
somewhere in a rule. -/
def valueSort (r : RuleShape S) (x : S.Var) : Set (Fin S.numSemirings) :=
  ⋃ c ∈ r.conditions, c.valueSort x

end RuleShape

/-- **Rule with algebraic constraints.** A rule
$A \leftarrow B_1, \dots, B_k, \neg C_1, \dots, \neg C_m$, where each of $A, B_j, C_j$ is an atom or
an algebraic constraint, either list of the body can be empty, and the head can also be $\bot$ (a
denial). The sort $s(x)$ of each variable $x$ that occurs in the rule must consist exactly of the
indices $i$ for which $x$ stands for a value of the semiring $\mathcal R_i$ in the rule. An
occurrence of $x$ as an argument of a predicate does not add an index. -/
structure Rule (S : Signature.{u, v, w}) extends RuleShape S where
  /-- Every variable of the rule has exactly the sort its occurrences in the rule ask for. -/
  sort_eq : ∀ x ∈ toRuleShape.vars, S.sort x = toRuleShape.valueSort x

/-- **Answer set program with algebraic constraints.** An ASP(AC) program is a set, not necessarily
finite, of rules over a common signature. Each rule
$A \leftarrow B_1, \dots, B_k, \neg C_1, \dots, \neg C_m$ has atoms or algebraic constraints as its
head and as its positive and negated body conditions; the head can also be $\bot$, and either body
list can be empty. In each rule, the sort of every variable that occurs there consists exactly of
the indices of the semirings for whose values the variable stands.

Source: [T. Eiter and R. Kiesel, *ASP(AC): Answer Set Programming with Algebraic Constraints*
(pp. 897–900, equation (1) and Definitions 3, 4, 7 and 9–11; p. 907, proof of
Theorem 23(ii))][eiter2020aspac] (not read; unverified). -/
abbrev Program (S : Signature.{u, v, w}) := Set (Rule S)

/-- **Ground program.** A program is ground if none of its rules has a local or a global
variable. -/
def Program.IsGround {S : Signature.{u, v, w}} (P : Program S) : Prop :=
  ∀ r ∈ P, r.localVars = ∅ ∧ r.globalVars = ∅

/-- A program is ground exactly when no variable occurs in any of its rules. -/
theorem Program.isGround_iff {S : Signature.{u, v, w}} {P : Program S} :
    P.IsGround ↔ ∀ r ∈ P, r.vars = ∅ := by
  refine forall₂_congr fun r _ ↦ ⟨fun ⟨hl, hg⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [RuleShape.globalVars, hl, Set.sdiff_empty] at hg
    exact hg
  · simp [RuleShape.globalVars, RuleShape.localVars, h]

end Cslib.LogicProgramming.AlgebraicConstraints
