/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.ALC
public import Mathlib.Data.Set.Card

/-!
# The description logic ALCSCC++

ALCSCC++ adds to the Boolean operations on concepts the constraint concepts `sat(φ)`, where `φ` is
a formula of quantifier-free Boolean algebra with Presburger arithmetic (QFBAPA) whose set variables
are role names and concepts. Over a finite interpretation, `sat(φ)` holds at an element `d` when `φ`
is true with each concept read as its whole extension and each role read as the set of successors
of `d`, so one constraint can compare counts of whole extensions with counts of successors.
ALCISCC++ also allows inverse roles.

## Main definitions

* `ExtendedConcept`: the concepts, with QFBAPA formulas nested inside `sat`.
* `Semantics`: an extension of each concept in each finite interpretation, with its defining
  equations, together with `Semantics.Satisfiable`, `Semantics.QueryHolds` and
  `Semantics.FiniteEntails`.
* `semanticsOfSignature`: the semantics, for any types of concept names and role names.
* `semantics`: the semantics over finite signatures, as the source fixes them.

## Implementation notes

Concepts occur as set variables inside the formulas of `sat`, so `ExtendedConcept` is a nested
inductive type. The extension is defined by structural recursion through that nesting, in one
mutual block that evaluates concepts, formulas, constraints, set terms, Presburger terms and set
variables. On formulas and terms, these helpers agree with the generic evaluation under the
substitution that reads concepts through their extensions and roles through successors, which gives
the equation for `sat`. The construction needs no finiteness of the signature, so the general
`semanticsOfSignature` carries it, and `semantics`, whose statement fixes finite sets of names as
the source does, is that construction.

## References

* [F. Baader, B. Bednarczyk and S. Rudolph, *Satisfiability and query answering in description
  logics with global and local cardinality constraints* (§2, pp. 4–5; §5, p. 21; §6,
  p. 23)][baader2020cardinality]
-/

@[expose] public section

namespace Cslib.Logic.Modal.ALCSCCPlusPlusWanted

/-- Set terms of quantifier-free Boolean algebra with Presburger arithmetic (QFBAPA): set
variables, the empty set `∅`, the universe `U`, and closure under intersection `∩`, union `∪`
and complement. -/
inductive SetTerm (Var : Type) where
  | var (v : Var)
  | empty
  | univ
  | inter (s t : SetTerm Var)
  | union (s t : SetTerm Var)
  | compl (s : SetTerm Var)

/-- Presburger terms of QFBAPA: integer constants `k`, cardinalities `|s|` of set terms `s`,
sums `k + l` of Presburger terms, and products `n · k` of a Presburger term by an integer
constant `n`. -/
inductive IntegerTerm (Var : Type) where
  | constant (k : Int)
  | card (s : SetTerm Var)
  | add (k l : IntegerTerm Var)
  | scale (n : Int) (k : IntegerTerm Var)

/-- Atomic QFBAPA constraints: `s = t` and `s ⊆ t` for set terms `s`, `t`, and `k = l`, `k < l`
and `n ∣ k` for Presburger terms `k`, `l` and an integer constant `n`. -/
inductive Constraint (Var : Type) where
  | setEq (s t : SetTerm Var)
  | subset (s t : SetTerm Var)
  | intEq (k l : IntegerTerm Var)
  | lt (k l : IntegerTerm Var)
  | divides (n : Int) (k : IntegerTerm Var)

/-- Boolean combinations of QFBAPA constraints. -/
inductive Formula (Var : Type) where
  | atom (c : Constraint Var)
  | and (p q : Formula Var)
  | or (p q : Formula Var)
  | not (p : Formula Var)

/-- The set a set term denotes under an assignment `σ` of sets to its variables: each variable
`v` denotes `σ v`, `∅` the empty set, `U` the whole domain, and `∩`, `∪` and complement are taken
in the domain. -/
def SetTerm.eval {Var Domain : Type} (σ : Var → Set Domain) : SetTerm Var → Set Domain
  | .var v => σ v
  | .empty => ∅
  | .univ => Set.univ
  | .inter s t => s.eval σ ∩ t.eval σ
  | .union s t => s.eval σ ∪ t.eval σ
  | .compl s => (s.eval σ)ᶜ

/-- The integer a Presburger term denotes under an assignment `σ` of sets of a finite domain to
its variables: a constant `k` denotes `k`, `|s|` the number of elements of the set `s` denotes,
and sums and products by constants are computed in the integers. -/
noncomputable def IntegerTerm.eval {Var Domain : Type} [Finite Domain]
    (σ : Var → Set Domain) : IntegerTerm Var → Int
  | .constant k => k
  | .card s => (s.eval σ).ncard
  | .add k l => k.eval σ + l.eval σ
  | .scale n k => n * k.eval σ

/-- Satisfaction of an atomic QFBAPA constraint under an assignment `σ` of sets of a finite
domain: `s = t` and `s ⊆ t` hold when the sets `s` and `t` denote are equal or included, and
`k = l`, `k < l` and `n ∣ k` hold when the integers `k` and `l` denote satisfy them. -/
def Constraint.Holds {Var Domain : Type} [Finite Domain]
    (σ : Var → Set Domain) : Constraint Var → Prop
  | .setEq s t => s.eval σ = t.eval σ
  | .subset s t => s.eval σ ⊆ t.eval σ
  | .intEq k l => k.eval σ = l.eval σ
  | .lt k l => k.eval σ < l.eval σ
  | .divides n k => n ∣ k.eval σ

/-- QFBAPA formulas use the ordinary Boolean operations on propositions. -/
def Formula.Holds {Var Domain : Type} [Finite Domain]
    (σ : Var → Set Domain) : Formula Var → Prop
  | .atom c => c.Holds σ
  | .and p q => p.Holds σ ∧ q.Holds σ
  | .or p q => p.Holds σ ∨ q.Holds σ
  | .not p => ¬ p.Holds σ

/-- Role terms: a role name `r`, and, when inverse roles are enabled, its inverse `r⁻`. -/
inductive RoleTerm (RoleName : Type) (inverseRoles : Bool) where
  | forward (r : RoleName)
  | inverse (r : RoleName) (enabled : inverseRoles = true)

/-- Extended concepts: every ALC concept, the conjunction `C ⊓ D`, disjunction `C ⊔ D` and
negation `¬C` of extended concepts, and `sat(φ)` for a QFBAPA formula `φ` whose set variables are
role terms and extended concepts. Constraint variables contain only proper subconcepts,
so the inductive syntax admits no cyclic concept definitions. -/
inductive ExtendedConcept (ConceptName RoleName : Type) (inverseRoles : Bool) where
  | alc (C : ALC.Concept ConceptName RoleName)
  | and (C D : ExtendedConcept ConceptName RoleName inverseRoles)
  | or (C D : ExtendedConcept ConceptName RoleName inverseRoles)
  | not (C : ExtendedConcept ConceptName RoleName inverseRoles)
  | sat (con : Formula
      (RoleTerm RoleName inverseRoles ⊕ ExtendedConcept ConceptName RoleName inverseRoles))

/-- Finite interpretations reuse the nonempty domain, model and individual denotations of ALC. -/
structure FiniteInterpretation (ConceptName RoleName Individual : Type) where
  base : ALC.Interpretation.{0, 0, 0, 0} ConceptName RoleName Individual
  finite_domain : Finite base.Domain

/-- Forward roles use the existing relation; inverse roles reverse its arguments. -/
def RoleTerm.Holds {ConceptName RoleName Individual : Type} {inverseRoles : Bool}
    (I : FiniteInterpretation ConceptName RoleName Individual) :
    RoleTerm RoleName inverseRoles → I.base.Domain → I.base.Domain → Prop
  | .forward r, d, e => I.base.modal.toFrame.diagonal r d e
  | .inverse r _, d, e => I.base.modal.toFrame.diagonal r e d

/-- An element's local role extension consists of its successors. -/
def RoleTerm.successors {ConceptName RoleName Individual : Type} {inverseRoles : Bool}
    (I : FiniteInterpretation ConceptName RoleName Individual)
    (d : I.base.Domain) (r : RoleTerm RoleName inverseRoles) : Set I.base.Domain :=
  {e | r.Holds I d e}

/-- A semantics of extended concepts over finite interpretations: an extension of each extended
concept in each finite interpretation such that an ALC concept denotes its ALC extension,
`C ⊓ D`, `C ⊔ D` and `¬C` denote the intersection, union and complement of the extensions, and
`sat(φ)` denotes the elements `d` at which `φ` holds when each role term denotes the set of
role successors of `d` and each extended concept denotes its extension. -/
structure Semantics (ConceptName RoleName : Type) (inverseRoles : Bool) where
  extension : {Individual : Type} → (I : FiniteInterpretation ConceptName RoleName Individual) →
    ExtendedConcept ConceptName RoleName inverseRoles → Set I.base.Domain
  alc_extension : ∀ (Individual : Type) (I : FiniteInterpretation ConceptName RoleName Individual)
    (C : ALC.Concept ConceptName RoleName),
    extension I (.alc C) = {d | Satisfies I.base.modal d C}
  and_extension : ∀ (Individual : Type) (I : FiniteInterpretation ConceptName RoleName Individual)
    (C D : ExtendedConcept ConceptName RoleName inverseRoles),
    extension I (.and C D) = extension I C ∩ extension I D
  or_extension : ∀ (Individual : Type) (I : FiniteInterpretation ConceptName RoleName Individual)
    (C D : ExtendedConcept ConceptName RoleName inverseRoles),
    extension I (.or C D) = extension I C ∪ extension I D
  not_extension : ∀ (Individual : Type) (I : FiniteInterpretation ConceptName RoleName Individual)
    (C : ExtendedConcept ConceptName RoleName inverseRoles),
    extension I (.not C) = (extension I C)ᶜ
  sat_extension : ∀ (Individual : Type) (I : FiniteInterpretation ConceptName RoleName Individual)
    (con : Formula
      (RoleTerm RoleName inverseRoles ⊕ ExtendedConcept ConceptName RoleName inverseRoles)),
    extension I (.sat con) =
      {d | letI := I.finite_domain
           con.Holds (fun v => match v with
             | .inl r => r.successors I d
             | .inr C => extension I C)}

-- These fields move unchanged from `main`; the structure docstrings describe them.
attribute [nolint docBlame] FiniteInterpretation.base Semantics.extension

/-- The substitution uses whole concept extensions globally and role successors locally. -/
def Semantics.substitution {ConceptName RoleName Individual : Type} {inverseRoles : Bool}
    (S : Semantics ConceptName RoleName inverseRoles)
    (I : FiniteInterpretation ConceptName RoleName Individual) (d : I.base.Domain) :
    (RoleTerm RoleName inverseRoles ⊕ ExtendedConcept ConceptName RoleName inverseRoles) →
      Set I.base.Domain
  | .inl r => r.successors I d
  | .inr C => S.extension I C

/-- Satisfiability requires a realizing element in some finite, nonempty interpretation. -/
def Semantics.Satisfiable {ConceptName RoleName : Type} {inverseRoles : Bool}
    (S : Semantics ConceptName RoleName inverseRoles)
    (C : ExtendedConcept ConceptName RoleName inverseRoles) : Prop :=
  ∃ I : FiniteInterpretation ConceptName RoleName Empty, (S.extension I C).Nonempty

/-- Conjunctive-query atoms over variables: role atoms `r(x, y)` for a role term `r`, and concept
atoms `C(z)` for an extended concept `C`. -/
inductive QueryAtom (ConceptName RoleName Var : Type) (inverseRoles : Bool) where
  | role (r : RoleTerm RoleName inverseRoles) (x y : Var)
  | concept (C : ExtendedConcept ConceptName RoleName inverseRoles) (z : Var)

/-- A conjunctive query: a finite list of query atoms; ordering and duplicate atoms do not
affect satisfaction. -/
abbrev ConjunctiveQuery (ConceptName RoleName Var : Type) (inverseRoles : Bool) :=
  List (QueryAtom ConceptName RoleName Var inverseRoles)

/-- Satisfaction of a query atom under an assignment `ρ` of domain elements to variables:
`r(x, y)` holds when `ρ y` is an `r`-successor of `ρ x`, and `C(z)` holds when `ρ z` is in the
extension of `C`. -/
def QueryAtom.Holds {ConceptName RoleName Individual Var : Type} {inverseRoles : Bool}
    (S : Semantics ConceptName RoleName inverseRoles)
    (I : FiniteInterpretation ConceptName RoleName Individual) (ρ : Var → I.base.Domain) :
    QueryAtom ConceptName RoleName Var inverseRoles → Prop
  | .role r x y => r.Holds I (ρ x) (ρ y)
  | .concept C z => ρ z ∈ S.extension I C

/-- Boolean conjunctive-query satisfaction existentially binds one shared assignment. -/
def Semantics.QueryHolds {ConceptName RoleName Individual Var : Type} {inverseRoles : Bool}
    (S : Semantics ConceptName RoleName inverseRoles)
    (I : FiniteInterpretation ConceptName RoleName Individual)
    (q : ConjunctiveQuery ConceptName RoleName Var inverseRoles) : Prop :=
  ∃ ρ : Var → I.base.Domain, ∀ a ∈ q, a.Holds S I ρ

/-- A knowledge base is supplied by its model predicate. Entailment quantifies over all
finite models, including their unnamed elements, and is therefore finite entailment. -/
def Semantics.FiniteEntails {ConceptName RoleName Individual Var : Type} {inverseRoles : Bool}
    (S : Semantics ConceptName RoleName inverseRoles)
    (modelsKB : FiniteInterpretation ConceptName RoleName Individual → Prop)
    (q : ConjunctiveQuery ConceptName RoleName Var inverseRoles) : Prop :=
  ∀ I : FiniteInterpretation ConceptName RoleName Individual, modelsKB I → S.QueryHolds I q

-- Cardinalities make the extension noncomputable.
noncomputable section

-- The helpers below compute extensions by one structural recursion through the formulas nested in
-- `sat`: on concepts, formulas, constraints, set terms, Presburger terms and set variables.
mutual

-- The extension of an extended concept in a finite interpretation.
@[nolint docBlame]
def extensionAux {ConceptName RoleName Individual : Type} {inverseRoles : Bool}
    (I : FiniteInterpretation ConceptName RoleName Individual) :
    ExtendedConcept ConceptName RoleName inverseRoles → Set I.base.Domain
  | .alc C => {d | Satisfies I.base.modal d C}
  | .and C D => extensionAux I C ∩ extensionAux I D
  | .or C D => extensionAux I C ∪ extensionAux I D
  | .not C => (extensionAux I C)ᶜ
  | .sat con => {d | formulaHoldsAux I d con}

-- Whether the formula of a constraint concept holds at `d`.
@[nolint docBlame]
def formulaHoldsAux {ConceptName RoleName Individual : Type} {inverseRoles : Bool}
    (I : FiniteInterpretation ConceptName RoleName Individual) (d : I.base.Domain) :
    Formula (RoleTerm RoleName inverseRoles ⊕ ExtendedConcept ConceptName RoleName inverseRoles) →
      Prop
  | .atom c => constraintHoldsAux I d c
  | .and p q => formulaHoldsAux I d p ∧ formulaHoldsAux I d q
  | .or p q => formulaHoldsAux I d p ∨ formulaHoldsAux I d q
  | .not p => ¬ formulaHoldsAux I d p

-- Whether an atomic constraint holds at `d`.
@[nolint docBlame]
def constraintHoldsAux {ConceptName RoleName Individual : Type}
    {inverseRoles : Bool} (I : FiniteInterpretation ConceptName RoleName Individual)
    (d : I.base.Domain) :
    Constraint
        (RoleTerm RoleName inverseRoles ⊕ ExtendedConcept ConceptName RoleName inverseRoles) →
      Prop
  | .setEq s t => setEvalAux I d s = setEvalAux I d t
  | .subset s t => setEvalAux I d s ⊆ setEvalAux I d t
  | .intEq k l => intEvalAux I d k = intEvalAux I d l
  | .lt k l => intEvalAux I d k < intEvalAux I d l
  | .divides n k => n ∣ intEvalAux I d k

-- The set a set term denotes at `d`.
@[nolint docBlame]
def setEvalAux {ConceptName RoleName Individual : Type} {inverseRoles : Bool}
    (I : FiniteInterpretation ConceptName RoleName Individual) (d : I.base.Domain) :
    SetTerm (RoleTerm RoleName inverseRoles ⊕ ExtendedConcept ConceptName RoleName inverseRoles) →
      Set I.base.Domain
  | .var v => varEvalAux I d v
  | .empty => ∅
  | .univ => Set.univ
  | .inter s t => setEvalAux I d s ∩ setEvalAux I d t
  | .union s t => setEvalAux I d s ∪ setEvalAux I d t
  | .compl s => (setEvalAux I d s)ᶜ

-- The integer a Presburger term denotes at `d`.
@[nolint docBlame]
def intEvalAux {ConceptName RoleName Individual : Type} {inverseRoles : Bool}
    (I : FiniteInterpretation ConceptName RoleName Individual) (d : I.base.Domain) :
    IntegerTerm
        (RoleTerm RoleName inverseRoles ⊕ ExtendedConcept ConceptName RoleName inverseRoles) →
      Int
  | .constant k => k
  | .card s => (setEvalAux I d s).ncard
  | .add k l => intEvalAux I d k + intEvalAux I d l
  | .scale n k => n * intEvalAux I d k

-- The set a set variable denotes at `d`: the successors of `d` for a role term, and the whole
-- extension for a concept.
@[nolint docBlame]
def varEvalAux {ConceptName RoleName Individual : Type} {inverseRoles : Bool}
    (I : FiniteInterpretation ConceptName RoleName Individual) (d : I.base.Domain) :
    RoleTerm RoleName inverseRoles ⊕ ExtendedConcept ConceptName RoleName inverseRoles →
      Set I.base.Domain
  | .inl r => r.successors I d
  | .inr C => extensionAux I C

end

section

variable {ConceptName RoleName Individual : Type} {inverseRoles : Bool}

private theorem setEvalAux_eq (I : FiniteInterpretation ConceptName RoleName Individual)
    (d : I.base.Domain)
    (s : SetTerm
      (RoleTerm RoleName inverseRoles ⊕ ExtendedConcept ConceptName RoleName inverseRoles)) :
    setEvalAux I d s = s.eval (varEvalAux I d) := by
  induction s with
  | var v => rfl
  | empty => rfl
  | univ => rfl
  | inter s t hs ht => simp only [setEvalAux, SetTerm.eval, hs, ht]
  | union s t hs ht => simp only [setEvalAux, SetTerm.eval, hs, ht]
  | compl s hs => simp only [setEvalAux, SetTerm.eval, hs]

private theorem intEvalAux_eq (I : FiniteInterpretation ConceptName RoleName Individual)
    (d : I.base.Domain)
    (k : IntegerTerm
      (RoleTerm RoleName inverseRoles ⊕ ExtendedConcept ConceptName RoleName inverseRoles)) :
    intEvalAux I d k = @IntegerTerm.eval _ _ I.finite_domain (varEvalAux I d) k := by
  induction k with
  | constant k => rfl
  | card s => simp only [intEvalAux, IntegerTerm.eval, setEvalAux_eq]
  | add k l hk hl => simp only [intEvalAux, IntegerTerm.eval, hk, hl]
  | scale n k hk => simp only [intEvalAux, IntegerTerm.eval, hk]

private theorem constraintHoldsAux_iff (I : FiniteInterpretation ConceptName RoleName Individual)
    (d : I.base.Domain)
    (c : Constraint
      (RoleTerm RoleName inverseRoles ⊕ ExtendedConcept ConceptName RoleName inverseRoles)) :
    constraintHoldsAux I d c ↔ @Constraint.Holds _ _ I.finite_domain (varEvalAux I d) c := by
  cases c <;> simp only [constraintHoldsAux, Constraint.Holds, setEvalAux_eq, intEvalAux_eq]

private theorem formulaHoldsAux_iff (I : FiniteInterpretation ConceptName RoleName Individual)
    (d : I.base.Domain)
    (p : Formula
      (RoleTerm RoleName inverseRoles ⊕ ExtendedConcept ConceptName RoleName inverseRoles)) :
    formulaHoldsAux I d p ↔ @Formula.Holds _ _ I.finite_domain (varEvalAux I d) p := by
  induction p with
  | atom c => simp only [formulaHoldsAux, Formula.Holds, constraintHoldsAux_iff]
  | and p q hp hq => simp only [formulaHoldsAux, Formula.Holds, hp, hq]
  | or p q hp hq => simp only [formulaHoldsAux, Formula.Holds, hp, hq]
  | not p hp => simp only [formulaHoldsAux, Formula.Holds, hp]

end

/-- **ALCSCC++ semantics over any signature.** For arbitrary sets $N_C$ of concept names and
$N_R$ of role names, not necessarily finite, this is the assignment of an extension $C^I$ to every
extended concept $C$ in every finite interpretation $I$ in which an ALC concept has its ALC
extension, $(C \sqcap D)^I = C^I \cap D^I$, $(C \sqcup D)^I = C^I \cup D^I$,
$(\neg C)^I = \Delta^I \setminus C^I$, and $\mathrm{sat}(\varphi)^I$ is the set of elements $d$
at which the formula $\varphi$ holds when every concept stands for its extension and every role
term $r$ for the set of $r$-successors of $d$.

Source: derived here, for the semantics of [F. Baader, B. Bednarczyk and S. Rudolph, *Satisfiability
and query answering in description logics with global and local cardinality constraints*
(§2, pp. 4–5; §5, p. 21, for inverse roles)][baader2020cardinality], which fixes finite sets of
concept and role names (Definition 1, p. 4). -/
def semanticsOfSignature (ConceptName RoleName : Type) (inverseRoles : Bool) :
    Semantics ConceptName RoleName inverseRoles :=
  { extension := fun I C => extensionAux I C
    alc_extension := fun _ _ _ => rfl
    and_extension := fun _ _ _ _ => rfl
    or_extension := fun _ _ _ _ => rfl
    not_extension := fun _ _ _ => rfl
    sat_extension := fun _ I con => by
      ext d
      change formulaHoldsAux I d con ↔ _
      rw [formulaHoldsAux_iff, Set.mem_ofPred_eq]
      exact Iff.of_eq (congrArg (fun σ => @Formula.Holds _ _ I.finite_domain σ con)
        (funext fun v => by cases v <;> rfl)) }

-- `semanticsOfSignature` needs no finiteness of the signature; the page's statement fixes it.
/-- The description logic ALCSCC++ (`inverseRoles = false`) and its inverse-role extension
ALCISCC++ (`inverseRoles = true`), over finite concept-name and role-name signatures.
The wanted data assign extensions obeying `Semantics`' equations: unchanged ALC semantics,
Boolean operations and QFBAPA constraints mixing whole concept extensions with local role
successors. Interpretations are finite and nonempty; `Satisfiable`, `QueryHolds` and
`FiniteEntails` give concept satisfiability, Boolean conjunctive queries and finite entailment.
Baader, Bednarczyk and Rudolph build concepts from concept names with `⊓`, `⊔`, `¬` and `sat(c)`
for a single set or cardinality constraint `c`; this syntax also admits every ALC concept and
Boolean combinations of constraints inside `sat`.

Source: Baader, Bednarczyk and Rudolph, "Satisfiability and query answering in description
logics with global and local cardinality constraints", ECAI 2020,
doi:10.3233/FAIA200146, [arXiv:2002.06072v1](https://arxiv.org/abs/2002.06072v1),
Sections 2, 5 and 6. -/
@[nolint unusedArguments]
def semantics (ConceptName RoleName : Type) [Finite ConceptName] [Finite RoleName]
    (inverseRoles : Bool) : Semantics ConceptName RoleName inverseRoles :=
  semanticsOfSignature ConceptName RoleName inverseRoles

end

end Cslib.Logic.Modal.ALCSCCPlusPlusWanted
