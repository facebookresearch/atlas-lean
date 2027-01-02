/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.ALCSCCPlusPlus
public import Mathlib.Data.PFun
public import Mathlib.ModelTheory.Complexity

/-!
# The description logic ALCSCC

ALCSCC adds to the Boolean operations on concepts the successor restrictions
$\mathrm{succ}(\mathit{con})$, where $\mathit{con}$ is a constraint of quantifier-free Boolean
algebra with Presburger arithmetic (QFBAPA) over the role successors of an element, so that the
numbers of successors in different roles and concepts can be compared. The file also defines the
transitivity axioms of $\mathcal{SSCC}$, feature roles over a concrete domain, JD concrete domains,
and $\mathcal{ALCSCC}^{++}(\mathcal D)$, in which feature roles occur as set variables in
sat-restrictions.

## Main definitions

* `QFBAPA.PresburgerAtom`, `QFBAPA.PresburgerExpr`, `QFBAPA.Constraint` and `QFBAPA.Formula`: the
  QFBAPA syntax; `QFBAPA.Assignment`, `QFBAPA.Constraint.IsSolution` and
  `QFBAPA.Formula.IsSolution`: its solutions.
* `Concept`: ALCSCC concepts.
* `Interpretation`: finitely branching interpretations; `Interpretation.localAssignment`: the
  assignment $\sigma_d$ an element induces.
* `Semantics` and `semantics`: the extensions of concepts.
* `Inclusion`, `TBox` and `TBox.Consistent`: TBoxes and their consistency.
* `Interpretation.SatisfiesTrans`, `SSCCTBox` and `SSCCTBox.Consistent`: transitivity axioms.
* `ConcreteDomain`, `Pointer`, `FeatureRole` and `FeatureRole.Relates`: feature roles.
* `IsEqualityFree` and `ConcreteDomain.IsJD`: JD concrete domains.
* `ALCSCCPlusPlusD.Concept`, `ALCSCCPlusPlusD.Interpretation`,
  `ALCSCCPlusPlusD.Interpretation.extension` and `ALCSCCPlusPlusD.TBox.Consistent`:
  $\mathcal{ALCSCC}^{++}(\mathcal D)$.

## Conventions

* Set terms are `Cslib.Logic.Modal.ALCSCCPlusPlusWanted.SetTerm`, evaluated in the universe of an
  assignment: $\emptyset$, $\mathcal U$ and complements are taken in that universe.
* A Presburger expression $n_0 + n_1 t_1 + \cdots + n_k t_k$ is `QFBAPA.PresburgerExpr.const`
  $n_0$ followed by one `QFBAPA.PresburgerExpr.addTerm` step for each term $n_i t_i$.
* An interpretation is a `Cslib.Logic.Modal.ALC.Interpretation` with no individual names, finitely
  branching; a TBox is a list of inclusions; feature names denote partial functions (`PFun`);
  quantifier-free formulas are Mathlib's `FirstOrder.Language.BoundedFormula.IsQF`.
* $\mathcal{ALCSCC}^{++}(\mathcal D)$ uses
  `Cslib.Logic.Modal.ALCSCCPlusPlusWanted.semanticsOfSignature`, with the feature roles as role
  names.

## References

* [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
  Cardinality Restrictions in Description Logics* (Sections 2, 3 and 6)][baader2025concrete]
  (not read; unverified)
-/

@[expose] public section

namespace Cslib.Logic.Modal.ALCSCC

open ALCSCCPlusPlusWanted (SetTerm)

namespace QFBAPA

/-- **Presburger atoms of QFBAPA.** An atom of a Presburger expression is a cardinality $|s|$ of a
set term $s$ or an integer variable.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 2 (concrete domains, JD,
QFBAPA))][baader2025concrete] (not read; unverified). -/
inductive PresburgerAtom (SetVar IntVar : Type) where
  | card (s : SetTerm SetVar)
  | intVar (x : IntVar)

/-- **Presburger expressions of QFBAPA.** The expressions $n_0 + n_1 t_1 + \cdots + n_k t_k$ with
natural numbers $n_0, \ldots, n_k$ and Presburger atoms $t_1, \ldots, t_k$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 2 (concrete domains, JD,
QFBAPA))][baader2025concrete] (not read; unverified). -/
inductive PresburgerExpr (SetVar IntVar : Type) where
  | const (n : ℕ)
  | addTerm (ℓ : PresburgerExpr SetVar IntVar) (n : ℕ) (t : PresburgerAtom SetVar IntVar)

/-- **Constraints of QFBAPA.** The set constraints $s \subseteq t$ and $s = t$ for set terms $s$
and $t$, and the numerical constraints $\ell = \ell'$, $\ell < \ell'$ and $n \mid \ell$ for
Presburger expressions $\ell$ and $\ell'$ and a natural number $n$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 2 (concrete domains, JD,
QFBAPA))][baader2025concrete] (not read; unverified). -/
inductive Constraint (SetVar IntVar : Type) where
  | subset (s t : SetTerm SetVar)
  | setEq (s t : SetTerm SetVar)
  | intEq (ℓ ℓ' : PresburgerExpr SetVar IntVar)
  | lt (ℓ ℓ' : PresburgerExpr SetVar IntVar)
  | dvd (n : ℕ) (ℓ : PresburgerExpr SetVar IntVar)

/-- **Formulas of QFBAPA.** The Boolean combinations of set and numerical constraints.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 2 (concrete domains, JD,
QFBAPA))][baader2025concrete] (not read; unverified). -/
inductive Formula (SetVar IntVar : Type) where
  | atom (c : Constraint SetVar IntVar)
  | not (φ : Formula SetVar IntVar)
  | and (φ ψ : Formula SetVar IntVar)
  | or (φ ψ : Formula SetVar IntVar)

/-- **Assignments of QFBAPA.** An assignment of a finite set $\mathcal U$ to the universe, a
subset of $\mathcal U$ to each set variable and an integer to each integer variable.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 2 (concrete domains, JD,
QFBAPA))][baader2025concrete] (not read; unverified). -/
structure Assignment (SetVar IntVar : Type) where
  /-- The universe $\mathcal U$. -/
  Univ : Type
  /-- The universe is finite. -/
  finite_univ : Finite Univ
  /-- The subset of the universe assigned to each set variable. -/
  set : SetVar → Set Univ
  /-- The integer assigned to each integer variable. -/
  int : IntVar → ℤ

variable {SetVar IntVar : Type}

/-- **Value of a Presburger atom.** Under an assignment, the cardinality $|s|$ is the number of
elements of the set that $s$ denotes, and an integer variable has the integer assigned to it.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 2 (concrete domains, JD,
QFBAPA))][baader2025concrete] (not read; unverified). -/
noncomputable def PresburgerAtom.eval (σ : Assignment SetVar IntVar) :
    PresburgerAtom SetVar IntVar → ℤ
  | .card s => ((s.eval σ.set).ncard : ℤ)
  | .intVar x => σ.int x

/-- **Value of a Presburger expression.** Under an assignment, $n_0 + n_1 t_1 + \cdots + n_k t_k$
denotes the integer $n_0 + n_1 v_1 + \cdots + n_k v_k$, where $v_i$ is the value of the atom
$t_i$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 2 (concrete domains, JD,
QFBAPA))][baader2025concrete] (not read; unverified). -/
noncomputable def PresburgerExpr.eval (σ : Assignment SetVar IntVar) :
    PresburgerExpr SetVar IntVar → ℤ
  | .const n => n
  | .addTerm ℓ n t => ℓ.eval σ + n * t.eval σ

/-- **Solutions of a QFBAPA constraint.** An assignment is a solution of $s \subseteq t$ or
$s = t$ when the sets that $s$ and $t$ denote are included or equal, and of $\ell = \ell'$,
$\ell < \ell'$ or $n \mid \ell$ when the integers that $\ell$ and $\ell'$ denote satisfy that
relation.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 2 (concrete domains, JD,
QFBAPA))][baader2025concrete] (not read; unverified). -/
def Constraint.IsSolution (σ : Assignment SetVar IntVar) : Constraint SetVar IntVar → Prop
  | .subset s t => s.eval σ.set ⊆ t.eval σ.set
  | .setEq s t => s.eval σ.set = t.eval σ.set
  | .intEq ℓ ℓ' => ℓ.eval σ = ℓ'.eval σ
  | .lt ℓ ℓ' => ℓ.eval σ < ℓ'.eval σ
  | .dvd n ℓ => (n : ℤ) ∣ ℓ.eval σ

/-- **Solutions of a QFBAPA formula.** An assignment is a solution of a Boolean combination of
constraints when the combination is true with each constraint read as whether the assignment is a
solution of it.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 2 (concrete domains, JD,
QFBAPA))][baader2025concrete] (not read; unverified). -/
def Formula.IsSolution (σ : Assignment SetVar IntVar) : Formula SetVar IntVar → Prop
  | .atom c => c.IsSolution σ
  | .not φ => ¬ φ.IsSolution σ
  | .and φ ψ => φ.IsSolution σ ∧ ψ.IsSolution σ
  | .or φ ψ => φ.IsSolution σ ∨ ψ.IsSolution σ

end QFBAPA

/-- **Concepts of ALCSCC.** Concepts are built from concept names by negation $\neg$,
conjunction $\sqcap$ and successor restrictions $\mathrm{succ}(\mathit{con})$, where
$\mathit{con}$ is a QFBAPA set or numerical constraint, without integer variables, whose set
variables are role names and concepts.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 3 (ALCO, ALCOSCC, feature roles, TBoxes,
consistency))][baader2025concrete] (not read; unverified). -/
inductive Concept (ConceptName RoleName : Type) where
  | name (A : ConceptName)
  | not (C : Concept ConceptName RoleName)
  | and (C D : Concept ConceptName RoleName)
  | succ (con : QFBAPA.Constraint (RoleName ⊕ Concept ConceptName RoleName) Empty)

variable {ConceptName RoleName : Type}

/-- **All role successors.** In an interpretation, the set $\bigcup_{r \in N_R} r(d)$ of all role
successors of an element $d$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 3 (ALCO, ALCOSCC, feature roles, TBoxes,
consistency))][baader2025concrete] (not read; unverified). -/
def allRoleSuccessors (J : ALC.Interpretation.{0, 0, 0, 0} ConceptName RoleName Empty)
    (d : J.Domain) : Set J.Domain :=
  {e | ∃ r, J.modal.toFrame.diagonal r d e}

/-- **Finitely branching interpretations.** An interpretation $\mathcal I$ with a nonempty domain
$\Delta^{\mathcal I}$, a set $A^{\mathcal I}$ for each concept name $A$ and a relation
$r^{\mathcal I}$ for each role name $r$, in which the set
$\mathrm{ars}^{\mathcal I}(d) = \bigcup_{r \in N_R} r^{\mathcal I}(d)$ of all role successors of
each element $d$ is finite.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 3 (ALCO, ALCOSCC, feature roles, TBoxes,
consistency))][baader2025concrete] (not read; unverified). -/
structure Interpretation (ConceptName RoleName : Type) where
  /-- The domain, the sets of the concept names and the relations of the role names. -/
  base : ALC.Interpretation.{0, 0, 0, 0} ConceptName RoleName Empty
  /-- Each element has finitely many role successors. -/
  finitely_branching : ∀ d : base.Domain, (allRoleSuccessors base d).Finite

/-- **The assignment induced by an element.** Given the extensions $C^{\mathcal I}$ of the
concepts, an element $d$ induces the QFBAPA assignment $\sigma_d$ with
$\sigma_d(\mathcal U) = \mathrm{ars}^{\mathcal I}(d)$, $\sigma_d(r) = r^{\mathcal I}(d)$ for each
role name $r$ and $\sigma_d(C) = C^{\mathcal I} \cap \mathrm{ars}^{\mathcal I}(d)$ for each
concept $C$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 3 (ALCO, ALCOSCC, feature roles, TBoxes,
consistency))][baader2025concrete] (not read; unverified). -/
def Interpretation.localAssignment (I : Interpretation ConceptName RoleName)
    (extension : Concept ConceptName RoleName → Set I.base.Domain) (d : I.base.Domain) :
    QFBAPA.Assignment (RoleName ⊕ Concept ConceptName RoleName) Empty where
  Univ := allRoleSuccessors I.base d
  finite_univ := (I.finitely_branching d).to_subtype
  set
    | .inl r => {e | I.base.modal.toFrame.diagonal r d e}
    | .inr C => {e | (e : I.base.Domain) ∈ extension C}
  int x := x.elim

/-- **Semantics of ALCSCC.** An assignment of an extension $C^{\mathcal I}$ to each concept $C$ in
each finitely branching interpretation $\mathcal I$ such that a concept name $A$ denotes
$A^{\mathcal I}$, $(\neg C)^{\mathcal I} = \Delta^{\mathcal I} \setminus C^{\mathcal I}$,
$(C \sqcap D)^{\mathcal I} = C^{\mathcal I} \cap D^{\mathcal I}$, and an element $d$ belongs to
$\mathrm{succ}(\mathit{con})^{\mathcal I}$ iff the assignment $\sigma_d$ it induces is a solution
of $\mathit{con}$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 3 (ALCO, ALCOSCC, feature roles, TBoxes,
consistency))][baader2025concrete] (not read; unverified). -/
structure Semantics (ConceptName RoleName : Type) where
  /-- The extension of each concept in each finitely branching interpretation. -/
  extension : (I : Interpretation ConceptName RoleName) → Concept ConceptName RoleName →
    Set I.base.Domain
  /-- A concept name denotes its set. -/
  name_extension : ∀ (I : Interpretation ConceptName RoleName) (A : ConceptName),
    extension I (.name A) = {d | I.base.modal.v d A}
  /-- Negation denotes the complement. -/
  not_extension : ∀ (I : Interpretation ConceptName RoleName) (C : Concept ConceptName RoleName),
    extension I (.not C) = (extension I C)ᶜ
  /-- Conjunction denotes the intersection. -/
  and_extension : ∀ (I : Interpretation ConceptName RoleName)
    (C D : Concept ConceptName RoleName), extension I (.and C D) = extension I C ∩ extension I D
  /-- A successor restriction holds where the induced assignment solves its constraint. -/
  succ_extension : ∀ (I : Interpretation ConceptName RoleName)
    (con : QFBAPA.Constraint (RoleName ⊕ Concept ConceptName RoleName) Empty),
    extension I (.succ con) = {d | con.IsSolution (I.localAssignment (extension I) d)}

noncomputable section

-- The helpers below compute extensions by one structural recursion through the constraints nested
-- in successor restrictions.
mutual

-- The extension of a concept.
@[nolint docBlame]
def extensionAux (I : Interpretation ConceptName RoleName) :
    Concept ConceptName RoleName → Set I.base.Domain
  | .name A => {d | I.base.modal.v d A}
  | .not C => (extensionAux I C)ᶜ
  | .and C D => extensionAux I C ∩ extensionAux I D
  | .succ con => {d | constraintAux I d con}

-- Whether the constraint of a successor restriction holds at the element.
@[nolint docBlame]
def constraintAux (I : Interpretation ConceptName RoleName) (d : I.base.Domain) :
    QFBAPA.Constraint (RoleName ⊕ Concept ConceptName RoleName) Empty → Prop
  | .subset s t => setAux I d s ⊆ setAux I d t
  | .setEq s t => setAux I d s = setAux I d t
  | .intEq ℓ ℓ' => exprAux I d ℓ = exprAux I d ℓ'
  | .lt ℓ ℓ' => exprAux I d ℓ < exprAux I d ℓ'
  | .dvd n ℓ => (n : ℤ) ∣ exprAux I d ℓ

-- The set a set term denotes among the role successors of the element.
@[nolint docBlame]
def setAux (I : Interpretation ConceptName RoleName) (d : I.base.Domain) :
    SetTerm (RoleName ⊕ Concept ConceptName RoleName) → Set (allRoleSuccessors I.base d)
  | .var v => varAux I d v
  | .empty => ∅
  | .univ => Set.univ
  | .inter s t => setAux I d s ∩ setAux I d t
  | .union s t => setAux I d s ∪ setAux I d t
  | .compl s => (setAux I d s)ᶜ

-- The integer a Presburger expression denotes at the element.
@[nolint docBlame]
def exprAux (I : Interpretation ConceptName RoleName) (d : I.base.Domain) :
    QFBAPA.PresburgerExpr (RoleName ⊕ Concept ConceptName RoleName) Empty → ℤ
  | .const n => n
  | .addTerm ℓ n t => exprAux I d ℓ + n * atomAux I d t

-- The integer a Presburger atom denotes at the element.
@[nolint docBlame]
def atomAux (I : Interpretation ConceptName RoleName) (d : I.base.Domain) :
    QFBAPA.PresburgerAtom (RoleName ⊕ Concept ConceptName RoleName) Empty → ℤ
  | .card s => ((setAux I d s).ncard : ℤ)
  | .intVar x => x.elim

-- The set a set variable denotes at the element: its successors for a role name, and the members
-- of the extension among them for a concept.
@[nolint docBlame]
def varAux (I : Interpretation ConceptName RoleName) (d : I.base.Domain) :
    RoleName ⊕ Concept ConceptName RoleName → Set (allRoleSuccessors I.base d)
  | .inl r => {e | I.base.modal.toFrame.diagonal r d e}
  | .inr C => {e | (e : I.base.Domain) ∈ extensionAux I C}

end

section

variable (I : Interpretation ConceptName RoleName) (d : I.base.Domain)

private theorem varAux_eq :
    varAux I d = (I.localAssignment (extensionAux I) d).set := by
  funext v
  cases v <;> rfl

private theorem setAux_eq (s : SetTerm (RoleName ⊕ Concept ConceptName RoleName)) :
    setAux I d s = s.eval (I.localAssignment (extensionAux I) d).set := by
  induction s with
  | var v => exact congrFun (varAux_eq I d) v
  | empty => rfl
  | univ => rfl
  | inter s t hs ht => rw [setAux, hs, ht]; rfl
  | union s t hs ht => rw [setAux, hs, ht]; rfl
  | compl s hs => rw [setAux, hs]; rfl

private theorem atomAux_eq
    (t : QFBAPA.PresburgerAtom (RoleName ⊕ Concept ConceptName RoleName) Empty) :
    atomAux I d t = t.eval (I.localAssignment (extensionAux I) d) := by
  cases t with
  | card s => simp only [atomAux, QFBAPA.PresburgerAtom.eval, setAux_eq]; rfl
  | intVar x => exact x.elim

private theorem exprAux_eq
    (ℓ : QFBAPA.PresburgerExpr (RoleName ⊕ Concept ConceptName RoleName) Empty) :
    exprAux I d ℓ = ℓ.eval (I.localAssignment (extensionAux I) d) := by
  induction ℓ with
  | const n => rfl
  | addTerm ℓ n t hℓ => simp only [exprAux, QFBAPA.PresburgerExpr.eval, hℓ, atomAux_eq]

private theorem constraintAux_iff
    (con : QFBAPA.Constraint (RoleName ⊕ Concept ConceptName RoleName) Empty) :
    constraintAux I d con ↔ con.IsSolution (I.localAssignment (extensionAux I) d) := by
  cases con <;>
    simp only [constraintAux, QFBAPA.Constraint.IsSolution, setAux_eq, exprAux_eq] <;> rfl

end

/-- **The semantics of ALCSCC.** The extensions of the concepts in every finitely branching
interpretation, computed by recursion on concepts: a concept name denotes its set, negation and
conjunction denote the complement and the intersection, and $\mathrm{succ}(\mathit{con})$ denotes
the set of elements $d$ whose induced assignment $\sigma_d$ is a solution of $\mathit{con}$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 3 (ALCO, ALCOSCC, feature roles, TBoxes,
consistency))][baader2025concrete] (not read; unverified). -/
def semantics (ConceptName RoleName : Type) : Semantics ConceptName RoleName where
  extension I C := extensionAux I C
  name_extension _ _ := rfl
  not_extension _ _ := rfl
  and_extension _ _ _ := rfl
  succ_extension I con := by
    ext d
    exact constraintAux_iff I d con

end

/-- **Concept inclusions.** A concept inclusion $C \sqsubseteq D$ between ALCSCC concepts.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 3 (ALCO, ALCOSCC, feature roles, TBoxes,
consistency))][baader2025concrete] (not read; unverified). -/
structure Inclusion (ConceptName RoleName : Type) where
  /-- The concept $C$ on the left. -/
  lhs : Concept ConceptName RoleName
  /-- The concept $D$ on the right. -/
  rhs : Concept ConceptName RoleName

/-- **TBoxes.** A TBox is a finite set of concept inclusions.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 3 (ALCO, ALCOSCC, feature roles, TBoxes,
consistency))][baader2025concrete] (not read; unverified). -/
abbrev TBox (ConceptName RoleName : Type) := List (Inclusion ConceptName RoleName)

/-- **Consistency of a TBox.** A TBox is consistent if some finitely branching interpretation
$\mathcal I$ satisfies $C^{\mathcal I} \subseteq D^{\mathcal I}$ for all its inclusions
$C \sqsubseteq D$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 3 (ALCO, ALCOSCC, feature roles, TBoxes,
consistency))][baader2025concrete] (not read; unverified). -/
def TBox.Consistent (T : TBox ConceptName RoleName) : Prop :=
  ∃ I : Interpretation ConceptName RoleName,
    ∀ ax ∈ T, (semantics ConceptName RoleName).extension I ax.lhs ⊆
      (semantics ConceptName RoleName).extension I ax.rhs

/-- **Transitivity axioms.** An interpretation $\mathcal I$ satisfies the transitivity axiom
$\mathrm{trans}(r)$ of $\mathcal{SSCC}$ if the relation $r^{\mathcal I}$ is transitive.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 6 (sat-restrictions, ALCSCC++(D),
transitivity axioms))][baader2025concrete] (not read; unverified). -/
def Interpretation.SatisfiesTrans (I : Interpretation ConceptName RoleName) (r : RoleName) :
    Prop :=
  IsTrans I.base.Domain (I.base.modal.toFrame.diagonal r)

/-- **$\mathcal{SSCC}$ TBoxes.** A finite set of concept inclusions together with finitely many
transitivity axioms $\mathrm{trans}(r)$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 6 (sat-restrictions, ALCSCC++(D),
transitivity axioms))][baader2025concrete] (not read; unverified). -/
structure SSCCTBox (ConceptName RoleName : Type) where
  /-- The concept inclusions. -/
  inclusions : TBox ConceptName RoleName
  /-- The role names $r$ of the transitivity axioms $\mathrm{trans}(r)$. -/
  transitive : List RoleName

/-- **Consistency of an $\mathcal{SSCC}$ TBox.** An $\mathcal{SSCC}$ TBox is consistent if some
finitely branching interpretation satisfies all its concept inclusions and all its transitivity
axioms.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 6 (sat-restrictions, ALCSCC++(D),
transitivity axioms))][baader2025concrete] (not read; unverified). -/
def SSCCTBox.Consistent (T : SSCCTBox ConceptName RoleName) : Prop :=
  ∃ I : Interpretation ConceptName RoleName,
    (∀ ax ∈ T.inclusions, (semantics ConceptName RoleName).extension I ax.lhs ⊆
      (semantics ConceptName RoleName).extension I ax.rhs) ∧
    ∀ r ∈ T.transitive, I.SatisfiesTrans r

/-- **Concrete domains.** A concrete domain $\mathcal D = (D, P_1^{\mathcal D}, \ldots)$: a set
$D$ together with predicates $P^{\mathcal D} \subseteq D^k$, each predicate symbol $P$ having an
arity $k$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 2 (concrete domains, JD,
QFBAPA))][baader2025concrete] (not read; unverified). -/
structure ConcreteDomain where
  /-- The set $D$. -/
  Carrier : Type
  /-- The predicate symbols of each arity. -/
  Pred : ℕ → Type
  /-- The predicate $P^{\mathcal D}$ of each predicate symbol $P$. -/
  interp : {k : ℕ} → Pred k → (Fin k → Carrier) → Prop

/-- **Pointers.** A pointer is $f$ or $\mathit{next}\,f$ for a feature name $f$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 3 (ALCO, ALCOSCC, feature roles, TBoxes,
consistency))][baader2025concrete] (not read; unverified). -/
inductive Pointer (FeatureName : Type) where
  | here (f : FeatureName)
  | next (f : FeatureName)

/-- **Feature roles.** A feature role $P(\alpha_1, \ldots, \alpha_k)$ is a $k$-ary predicate
symbol $P$ of a concrete domain with $k$ pointers $\alpha_1, \ldots, \alpha_k$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 3 (ALCO, ALCOSCC, feature roles, TBoxes,
consistency))][baader2025concrete] (not read; unverified). -/
structure FeatureRole (𝒟 : ConcreteDomain) (FeatureName : Type) where
  /-- The arity $k$. -/
  arity : ℕ
  /-- The predicate symbol $P$. -/
  pred : 𝒟.Pred arity
  /-- The pointers $\alpha_1, \ldots, \alpha_k$. -/
  args : Fin arity → Pointer FeatureName

/-- **The relation of a feature role.** With each feature name $f$ interpreted as a partial
function $f^{\mathcal I}$ from a domain $\Delta$ into $D$, the feature role
$P(\alpha_1, \ldots, \alpha_k)$ relates $d$ to $e$ iff the features it reads are defined where
they are read, at $d$ for a pointer $f$ and at $e$ for a pointer $\mathit{next}\,f$, and their
values there satisfy $P$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 3 (ALCO, ALCOSCC, feature roles, TBoxes,
consistency))][baader2025concrete] (not read; unverified). -/
def FeatureRole.Relates {𝒟 : ConcreteDomain} {FeatureName Δ : Type}
    (feature : FeatureName → Δ →. 𝒟.Carrier) (R : FeatureRole 𝒟 FeatureName) (d e : Δ) :
    Prop :=
  ∃ v : Fin R.arity → 𝒟.Carrier,
    (∀ i, v i ∈ (match R.args i with
      | .here f => feature f d
      | .next f => feature f e)) ∧ 𝒟.interp R.pred v

/-- **The signature of a concrete domain.** The first-order language whose relation symbols are
the predicate symbols of the concrete domain, with no function symbols.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 2 (concrete domains, JD,
QFBAPA))][baader2025concrete] (not read; unverified). -/
def ConcreteDomain.signature (𝒟 : ConcreteDomain) : FirstOrder.Language where
  Functions _ := Empty
  Relations := 𝒟.Pred

instance (𝒟 : ConcreteDomain) : 𝒟.signature.Structure 𝒟.Carrier where
  funMap f := Empty.elim f
  RelMap P v := 𝒟.interp P v

/-- **Equality-free formulas.** A first-order formula is equality-free if none of its atomic
subformulas is an equation between terms.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 2 (concrete domains, JD,
QFBAPA))][baader2025concrete] (not read; unverified). -/
def IsEqualityFree {L : FirstOrder.Language} {α : Type} :
    {n : ℕ} → L.BoundedFormula α n → Prop
  | _, .falsum => True
  | _, .equal _ _ => False
  | _, .rel _ _ => True
  | _, .imp φ ψ => IsEqualityFree φ ∧ IsEqualityFree ψ
  | _, .all φ => IsEqualityFree φ

/-- **JD concrete domains.** A concrete domain is JD if equality on $D$ is definable by a
quantifier-free, equality-free first-order formula over its signature: some such formula
$\varphi(x, y)$ satisfies $\mathcal D \models \varphi(a, b)$ iff $a = b$, for all
$a, b \in D$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 2 (concrete domains, JD,
QFBAPA))][baader2025concrete] (not read; unverified). -/
def ConcreteDomain.IsJD (𝒟 : ConcreteDomain) : Prop :=
  ∃ φ : 𝒟.signature.Formula (Fin 2), FirstOrder.Language.BoundedFormula.IsQF φ ∧
    IsEqualityFree φ ∧ ∀ a b : 𝒟.Carrier, φ.Realize ![a, b] ↔ a = b

namespace ALCSCCPlusPlusD

open ALCSCCPlusPlusWanted (ExtendedConcept FiniteInterpretation semanticsOfSignature)

variable (𝒟 : ConcreteDomain) (ConceptName RoleName FeatureName : Type)

/-- **Concepts of $\mathcal{ALCSCC}^{++}(\mathcal D)$.** The concepts of $\mathcal{ALCSCC}^{++}$
over the concept names whose role names are the role names and the feature roles
$P(\alpha_1, \ldots, \alpha_k)$ over $\mathcal D$, so that feature roles may occur as set
variables in sat-restrictions. These concepts also include the restrictions $\exists R.C$ and
$\forall R.C$ for a feature role $R$, each expressible by a sat-restriction:
$\exists R.C = \mathrm{sat}(0 < |R \cap C|)$ and $\forall R.C = \mathrm{sat}(R \subseteq C)$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 6 (sat-restrictions, ALCSCC++(D),
transitivity axioms))][baader2025concrete] (not read; unverified). -/
abbrev Concept : Type :=
  ExtendedConcept ConceptName (RoleName ⊕ FeatureRole 𝒟 FeatureName) false

/-- **Interpretations of $\mathcal{ALCSCC}^{++}(\mathcal D)$.** A finite interpretation
$\mathcal I$ of the concept names and role names together with a partial function
$f^{\mathcal I}$ from $\Delta^{\mathcal I}$ into $D$ for each feature name $f$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 6 (sat-restrictions, ALCSCC++(D),
transitivity axioms))][baader2025concrete] (not read; unverified). -/
structure Interpretation where
  /-- The finite interpretation of the concept names and role names. -/
  base : FiniteInterpretation ConceptName RoleName Empty
  /-- The partial function of each feature name. -/
  feature : FeatureName → base.base.Domain →. 𝒟.Carrier

variable {𝒟 ConceptName RoleName FeatureName}

/-- **The relations of the role names and feature roles.** The finite interpretation of the
concept names, role names and feature roles in which a role name $r$ denotes $r^{\mathcal I}$ and
a feature role $P(\alpha_1, \ldots, \alpha_k)$ relates $d$ to $e$ iff the features it reads are
defined where they are read, at $d$ for a pointer $f$ and at $e$ for a pointer
$\mathit{next}\,f$, and their values there satisfy $P$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 6 (sat-restrictions, ALCSCC++(D),
transitivity axioms))][baader2025concrete] (not read; unverified). -/
def Interpretation.withFeatureRoles (I : Interpretation 𝒟 ConceptName RoleName FeatureName) :
    FiniteInterpretation ConceptName (RoleName ⊕ FeatureRole 𝒟 FeatureName) Empty where
  base :=
    { Domain := I.base.base.Domain
      nonempty_domain := I.base.base.nonempty_domain
      modal := ⟨⟨fun op d es => match op with
        | .inl r => I.base.base.modal.toFrame.diagonal r d (es PUnit.unit)
        | .inr R => R.Relates I.feature d (es PUnit.unit)⟩, I.base.base.modal.v⟩
      individual := Empty.elim }
  finite_domain := I.base.finite_domain

/-- **The semantics of $\mathcal{ALCSCC}^{++}(\mathcal D)$.** The extension of a concept in an
interpretation $\mathcal I$: its $\mathcal{ALCSCC}^{++}$ extension when role names and feature
roles denote their relations, so that $\mathrm{sat}(\mathit{con})$ holds at $d$ iff the
assignment with $\sigma(\mathcal U) = \Delta^{\mathcal I}$, $\sigma(r) = r^{\mathcal I}(d)$ for
every role name or feature role $r$ and $\sigma(C) = C^{\mathcal I}$ for every concept $C$ is a
solution of $\mathit{con}$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 6 (sat-restrictions, ALCSCC++(D),
transitivity axioms))][baader2025concrete] (not read; unverified). -/
noncomputable def Interpretation.extension (I : Interpretation 𝒟 ConceptName RoleName FeatureName)
    (C : Concept 𝒟 ConceptName RoleName FeatureName) : Set I.base.base.Domain :=
  (semanticsOfSignature ConceptName (RoleName ⊕ FeatureRole 𝒟 FeatureName) false).extension
    I.withFeatureRoles C

variable (𝒟 ConceptName RoleName FeatureName)

/-- **Concept inclusions of $\mathcal{ALCSCC}^{++}(\mathcal D)$.** A concept inclusion
$C \sqsubseteq D$ between concepts of $\mathcal{ALCSCC}^{++}(\mathcal D)$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 6 (sat-restrictions, ALCSCC++(D),
transitivity axioms))][baader2025concrete] (not read; unverified). -/
structure Inclusion where
  /-- The concept $C$ on the left. -/
  lhs : Concept 𝒟 ConceptName RoleName FeatureName
  /-- The concept $D$ on the right. -/
  rhs : Concept 𝒟 ConceptName RoleName FeatureName

/-- **TBoxes of $\mathcal{ALCSCC}^{++}(\mathcal D)$.** A finite set of concept inclusions of
$\mathcal{ALCSCC}^{++}(\mathcal D)$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 6 (sat-restrictions, ALCSCC++(D),
transitivity axioms))][baader2025concrete] (not read; unverified). -/
abbrev TBox : Type := List (Inclusion 𝒟 ConceptName RoleName FeatureName)

variable {𝒟 ConceptName RoleName FeatureName}

/-- **Consistency of an $\mathcal{ALCSCC}^{++}(\mathcal D)$ TBox.** A TBox is consistent if some
interpretation $\mathcal I$ satisfies $C^{\mathcal I} \subseteq D^{\mathcal I}$ for all its
inclusions $C \sqsubseteq D$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics* (Section 6 (sat-restrictions, ALCSCC++(D),
transitivity axioms))][baader2025concrete] (not read; unverified). -/
def TBox.Consistent (T : TBox 𝒟 ConceptName RoleName FeatureName) : Prop :=
  ∃ I : Interpretation 𝒟 ConceptName RoleName FeatureName,
    ∀ ax ∈ T, I.extension ax.lhs ⊆ I.extension ax.rhs

end ALCSCCPlusPlusD

end Cslib.Logic.Modal.ALCSCC
