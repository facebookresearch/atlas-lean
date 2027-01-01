/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.ALCI
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Basic.ExistsUnique
public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Relation

@[expose] public section

namespace WantedExt.Logic.ALCHIAbsWanted

open Cslib.Logic.Modal

universe u v w d l

/-- A role is a role name `r` or its inverse `r⁻`, interpreted as
`{(e, d) | (d, e) ∈ r^I}` (see `inverseCorrect`). -/
abbrev Role (RoleName : Type v) := ALCQIO.Role RoleName

/-- A role is base if it is a role name without inverse. -/
def Role.IsBase {RoleName : Type v} : Role RoleName → Prop
  | .name _ => True
  | .inv _ => False

/-- ALCI concepts are the ALC concepts with roles in place of role names. -/
abbrev ALCIConcept (ConceptName : Type u) (RoleName : Type v) :=
  ALCI.Concept ConceptName RoleName

/-- EL concepts over role names: built from concept names and `⊤` by `⊓` and `∃r.C`
with role names `r`. The ontology EL fragment uses `IsELConcept`, the lifting of this
predicate to `ALCIConcept` with `.name` roles only. -/
inductive IsEL (ConceptName : Type u) (RoleName : Type v) :
    ALC.Concept ConceptName RoleName → Prop where
  | atom (a : ConceptName) : IsEL ConceptName RoleName (.atom a)
  | top : IsEL ConceptName RoleName .true
  | conj {C D : ALC.Concept ConceptName RoleName} (hC : IsEL ConceptName RoleName C)
      (hD : IsEL ConceptName RoleName D) : IsEL ConceptName RoleName (C.and D)
  | existsRole (r : RoleName) {C : ALC.Concept ConceptName RoleName}
      (hC : IsEL ConceptName RoleName C) :
      IsEL ConceptName RoleName (.triangle r (fun _ => C))

/-- EL concepts as `ALCIConcept`s: built from concept names and `⊤` by `⊓` and `∃r.C`
with `.name` roles only. This lifts `IsEL` to the statements' concept type; the `EL^abs`
ontology fragment (`Ontology.IsEL`) requires all concepts in an ontology to satisfy it. -/
inductive IsELConcept (ConceptName : Type u) (RoleName : Type v) :
    ALCIConcept ConceptName RoleName → Prop where
  | atom (a : ConceptName) : IsELConcept ConceptName RoleName (.atom a)
  | top : IsELConcept ConceptName RoleName .true
  | conj {C D : ALCIConcept ConceptName RoleName}
      (hC : IsELConcept ConceptName RoleName C)
      (hD : IsELConcept ConceptName RoleName D) :
      IsELConcept ConceptName RoleName (C.and D)
  | existsRole (r : RoleName) {C : ALCIConcept ConceptName RoleName}
      (hC : IsELConcept ConceptName RoleName C) :
      IsELConcept ConceptName RoleName (.triangle (.name r) (fun _ => C))

/-- ALC concepts as `ALCIConcept`s: those with no inverse roles. Atoms and `⊥` are ALC;
`¬` and `∨` preserve ALC-ness; `∃R.C` (`.triangle`) is ALC only for `.name` roles with
ALC arguments. Derived `⊤`, `⊓` and `∀R.C` (`∇`) with base roles satisfy this via their
`⊥`/`¬`/`∨`/`△` expansions. The `ALC^abs` ontology fragment (`Ontology.IsALC`) requires
all concepts to satisfy this and forbids labeled role inclusions. -/
inductive IsALCConcept (ConceptName : Type u) (RoleName : Type v) :
    ALCIConcept ConceptName RoleName → Prop where
  | atom (a : ConceptName) : IsALCConcept ConceptName RoleName (.atom a)
  | false : IsALCConcept ConceptName RoleName .false
  | not {C : ALCIConcept ConceptName RoleName}
      (h : IsALCConcept ConceptName RoleName C) :
      IsALCConcept ConceptName RoleName (.not C)
  | or {C D : ALCIConcept ConceptName RoleName}
      (hC : IsALCConcept ConceptName RoleName C)
      (hD : IsALCConcept ConceptName RoleName D) :
      IsALCConcept ConceptName RoleName (.or C D)
  | existsBase (r : RoleName) {C : ALCIConcept ConceptName RoleName}
      (hC : IsALCConcept ConceptName RoleName C) :
      IsALCConcept ConceptName RoleName (.triangle (.name r) (fun _ => C))

/-- A query atom: a concept atom `C(x)` with a possibly compound ALCI concept, or a role atom
`r(x, y)` with a role name, where `r⁻(x, y)` stands for `r(y, x)`. Variables are natural
numbers. -/
inductive DLAtom (ConceptName : Type u) (RoleName : Type v) where
  | concept (C : ALCIConcept ConceptName RoleName) (x : ℕ)
  | role (r : RoleName) (x y : ℕ)

/-- The variables occurring in an atom: a concept atom `C(x)` produces `[x]`; a role atom
`r(x, y)` produces `[x, y]`. -/
def DLAtom.vars {ConceptName : Type u} {RoleName : Type v} :
    DLAtom ConceptName RoleName → List ℕ
  | .concept _ x => [x]
  | .role _ x y => [x, y]

/-- A conjunctive query: answer variables `x̄` and a finite conjunction of atoms. -/
structure DLQuery (ConceptName : Type u) (RoleName : Type v) where
  answerVars : List ℕ
  atoms : List (DLAtom ConceptName RoleName)

/-- The variables occurring in the atoms of `q`: the concatenation of `DLAtom.vars` over
`q.atoms` in atom order, without deduplication (repetitions retained). -/
def DLQuery.atomVars {ConceptName : Type u} {RoleName : Type v}
    (q : DLQuery ConceptName RoleName) : List ℕ :=
  q.atoms.flatMap DLAtom.vars

/-- A query is full if all its variables are answer variables. -/
def DLQuery.IsFull {ConceptName : Type u} {RoleName : Type v}
    (q : DLQuery ConceptName RoleName) : Prop :=
  ∀ x ∈ q.atomVars, x ∈ q.answerVars

/-- Every answer variable occurs in some atom. This is the source's global requirement on
conjunctive queries, with `⊤(x)` written out. -/
def DLQuery.WellFormed {ConceptName : Type u} {RoleName : Type v}
    (q : DLQuery ConceptName RoleName) : Prop :=
  ∀ x ∈ q.answerVars, x ∈ q.atomVars

/-- Two variables are adjacent when a role atom mentions both, in either order. -/
def DLQuery.Adj {ConceptName : Type u} {RoleName : Type v}
    (q : DLQuery ConceptName RoleName) (x y : ℕ) : Prop :=
  ∃ r : RoleName, DLAtom.role r x y ∈ q.atoms ∨ DLAtom.role r y x ∈ q.atoms

/-- A query is connected if the graph on its variables with an edge for each role atom is
connected: every two atom variables are linked by a role-atom path. -/
def DLQuery.IsConnected {ConceptName : Type u} {RoleName : Type v}
    (q : DLQuery ConceptName RoleName) : Prop :=
  ∀ x ∈ q.atomVars, ∀ y ∈ q.atomVars, Relation.ReflTransGen q.Adj x y

/-- Queries of the role-query form `C₁(x) ∧ R(x, y) ∧ C₂(y)`: two answer variables and exactly
those three atoms, with `R = r⁻` read as `r(y, x)`. -/
def DLQuery.IsRoleQuery {ConceptName : Type u} {RoleName : Type v}
    (q : DLQuery ConceptName RoleName) : Prop :=
  ∃ (C₁ C₂ : ALCIConcept ConceptName RoleName) (x y : ℕ),
    q.answerVars = [x, y] ∧
      ((∃ r : RoleName,
        q.atoms = [DLAtom.concept C₁ x, DLAtom.role r x y, DLAtom.concept C₂ y]) ∨
      (∃ r : RoleName,
        q.atoms = [DLAtom.concept C₁ x, DLAtom.role r y x, DLAtom.concept C₂ y]))

/-- An atom is ALC if its concept (for concept atoms) has no inverse roles; role atoms use
role names and are always ALC. -/
def DLAtom.IsALC {ConceptName : Type u} {RoleName : Type v} :
    DLAtom ConceptName RoleName → Prop
  | .concept C _ => IsALCConcept ConceptName RoleName C
  | .role _ _ _ => True

/-- An atom is EL if its concept (for concept atoms) is an EL concept; role atoms are
always EL. -/
def DLAtom.IsEL {ConceptName : Type u} {RoleName : Type v} :
    DLAtom ConceptName RoleName → Prop
  | .concept C _ => IsELConcept ConceptName RoleName C
  | .role _ _ _ => True

/-- A query is ALC if all its atoms are ALC. -/
def DLQuery.IsALC {ConceptName : Type u} {RoleName : Type v}
    (q : DLQuery ConceptName RoleName) : Prop :=
  ∀ a ∈ q.atoms, DLAtom.IsALC a

/-- A query is EL if all its atoms are EL. -/
def DLQuery.IsEL {ConceptName : Type u} {RoleName : Type v}
    (q : DLQuery ConceptName RoleName) : Prop :=
  ∀ a ∈ q.atoms, DLAtom.IsEL a

/-- The statements of an `ALCHI^abs` ontology: labeled concept and role inclusions, concept
refinements and abstractions, and role refinements and abstractions. In role statements `nx`
splits the answer variables of `q` into `x̄` (the first `nx`) and `ȳ` (the rest), the two
ensembles; `qR` is the refining role query. Well-formedness (`Statement.WellFormed`)
requires `0 < nx < q.answerVars.length`, so both `x̄` and `ȳ` are nonempty. -/
inductive Statement (ConceptName : Type u) (RoleName : Type v) (Level : Type l) where
  | labeledCI (C D : ALCIConcept ConceptName RoleName) (L : Level)
  | labeledRI (R S : Role RoleName) (L : Level)
  | conceptRefinement (L : Level) (q : DLQuery ConceptName RoleName) (L' : Level)
      (C : ALCIConcept ConceptName RoleName)
  | conceptAbstraction (L' : Level) (C : ALCIConcept ConceptName RoleName) (L : Level)
      (q : DLQuery ConceptName RoleName)
  | roleRefinement (L : Level) (q : DLQuery ConceptName RoleName) (nx : ℕ) (L' : Level)
      (qR : DLQuery ConceptName RoleName)
  | roleAbstraction (L' : Level) (R : Role RoleName) (L : Level)
      (q : DLQuery ConceptName RoleName) (nx : ℕ)

/-- Statement well-formedness, constructor by constructor: labeled inclusions are always
well-formed; concept refinements require `q.IsFull ∧ q.WellFormed` (every atom variable is
an answer variable and every answer variable occurs in an atom); concept abstractions add
`q.IsConnected`; role refinements require `q.IsFull ∧ q.WellFormed` for `q`,
`qR.IsFull ∧ qR.WellFormed ∧ qR.IsRoleQuery` for the role query, and
`0 < nx ∧ nx < q.answerVars.length` for the ensemble split; role abstractions require
`q.IsFull ∧ q.WellFormed ∧ q.IsConnected` and the same `nx` bounds. -/
def Statement.WellFormed {ConceptName : Type u} {RoleName : Type v} {Level : Type l} :
    Statement ConceptName RoleName Level → Prop
  | .labeledCI _ _ _ => True
  | .labeledRI _ _ _ => True
  | .conceptRefinement _ q _ _ => q.IsFull ∧ q.WellFormed
  | .conceptAbstraction _ _ _ q => q.IsFull ∧ q.WellFormed ∧ q.IsConnected
  | .roleRefinement _ q nx _ qR =>
      q.IsFull ∧ q.WellFormed ∧ qR.IsFull ∧ qR.WellFormed ∧ qR.IsRoleQuery ∧
        0 < nx ∧ nx < q.answerVars.length
  | .roleAbstraction _ _ _ q nx =>
      q.IsFull ∧ q.WellFormed ∧ q.IsConnected ∧ 0 < nx ∧ nx < q.answerVars.length

/-- Statement well-formedness under the extension with quantified variables, constructor by
constructor: fullness is dropped, so queries may use non-answer (existentially quantified)
variables; connectedness in abstractions, the role-query shape, and the `nx` bounds are
kept. Labeled inclusions are always well-formed; concept refinements require `q.WellFormed`;
concept abstractions require `q.WellFormed ∧ q.IsConnected`; role refinements require
`q.WellFormed ∧ qR.WellFormed ∧ qR.IsRoleQuery` and `0 < nx ∧ nx < q.answerVars.length`;
role abstractions require `q.WellFormed ∧ q.IsConnected` and the same `nx` bounds. -/
def Statement.WellFormedQuantified {ConceptName : Type u} {RoleName : Type v}
    {Level : Type l} : Statement ConceptName RoleName Level → Prop
  | .labeledCI _ _ _ => True
  | .labeledRI _ _ _ => True
  | .conceptRefinement _ q _ _ => q.WellFormed
  | .conceptAbstraction _ _ _ q => q.WellFormed ∧ q.IsConnected
  | .roleRefinement _ q nx _ qR =>
      q.WellFormed ∧ qR.WellFormed ∧ qR.IsRoleQuery ∧
        0 < nx ∧ nx < q.answerVars.length
  | .roleAbstraction _ _ _ q nx =>
      q.WellFormed ∧ q.IsConnected ∧ 0 < nx ∧ nx < q.answerVars.length

/-- A statement is ALC if it has no inverse roles and no labeled role inclusions: labeled
concept inclusions need ALC concepts; labeled role inclusions are forbidden; concept
refinements and abstractions need ALC queries and concepts; role refinements need ALC `q`
and `qR`; role abstractions need a base role and an ALC `q`. -/
def Statement.IsALC {ConceptName : Type u} {RoleName : Type v} {Level : Type l} :
    Statement ConceptName RoleName Level → Prop
  | .labeledCI C D _ => IsALCConcept _ _ C ∧ IsALCConcept _ _ D
  | .labeledRI _ _ _ => False
  | .conceptRefinement _ q _ C => q.IsALC ∧ IsALCConcept _ _ C
  | .conceptAbstraction _ C _ q => IsALCConcept _ _ C ∧ q.IsALC
  | .roleRefinement _ q _ _ qR => q.IsALC ∧ qR.IsALC
  | .roleAbstraction _ R _ q _ => R.IsBase ∧ q.IsALC

/-- A statement is ALCI if it has no labeled role inclusions (inverse roles allowed). -/
def Statement.IsALCI {ConceptName : Type u} {RoleName : Type v} {Level : Type l} :
    Statement ConceptName RoleName Level → Prop
  | .labeledCI _ _ _ => True
  | .labeledRI _ _ _ => False
  | .conceptRefinement _ _ _ _ => True
  | .conceptAbstraction _ _ _ _ => True
  | .roleRefinement _ _ _ _ _ => True
  | .roleAbstraction _ _ _ _ _ => True

/-- A statement is EL if its concepts are EL, its roles base, and it has no labeled role
inclusions: labeled concept inclusions need EL concepts; labeled role inclusions are
forbidden; concept refinements and abstractions need EL queries and concepts; role
refinements need EL `q` and `qR`; role abstractions need a base role and an EL `q`. -/
def Statement.IsEL {ConceptName : Type u} {RoleName : Type v} {Level : Type l} :
    Statement ConceptName RoleName Level → Prop
  | .labeledCI C D _ => IsELConcept _ _ C ∧ IsELConcept _ _ D
  | .labeledRI _ _ _ => False
  | .conceptRefinement _ q _ C => q.IsEL ∧ IsELConcept _ _ C
  | .conceptAbstraction _ C _ q => IsELConcept _ _ C ∧ q.IsEL
  | .roleRefinement _ q _ _ qR => q.IsEL ∧ qR.IsEL
  | .roleAbstraction _ R _ q _ => R.IsBase ∧ q.IsEL

/-- An `ALCHI^abs` ontology is a finite set of statements of the six forms above, each
well-formed (full queries, connected in abstractions, role queries of the
`C₁(x) ∧ R(x, y) ∧ C₂(y)` form, and valid ensemble splits `0 < nx < length`).
Order and repetition of the list do not affect semantics. -/
structure Ontology (ConceptName : Type u) (RoleName : Type v) (Level : Type l) where
  statements : List (Statement ConceptName RoleName Level)
  wellformed : ∀ s ∈ statements, s.WellFormed

/-- A fragment is named by the four Boolean switches for the admitted refinement and
abstraction statements: `conceptRefinement` (`[cr]`), `conceptAbstraction` (`[ca]`),
`roleRefinement` (`[rr]`) and `roleAbstraction` (`[ra]`). Labeled inclusions are always
admitted, regardless of the switches. -/
structure Fragment where
  conceptRefinement : Bool
  conceptAbstraction : Bool
  roleRefinement : Bool
  roleAbstraction : Bool

/-- An ontology lies in a fragment when all its statements are admitted: every statement in
`O.statements` is checked; labeled concept and role inclusions are always accepted; each
refinement or abstraction constructor requires its corresponding `Fragment` switch to equal
`true`. -/
def Ontology.InFragment {ConceptName : Type u} {RoleName : Type v} {Level : Type l}
    (O : Ontology ConceptName RoleName Level) (F : Fragment) : Prop :=
  ∀ s ∈ O.statements, match s with
    | .labeledCI _ _ _ => True
    | .labeledRI _ _ _ => True
    | .conceptRefinement _ _ _ _ => F.conceptRefinement = true
    | .conceptAbstraction _ _ _ _ => F.conceptAbstraction = true
    | .roleRefinement _ _ _ _ _ => F.roleRefinement = true
    | .roleAbstraction _ _ _ _ _ => F.roleAbstraction = true

/-- An ontology is ALC if all its statements are ALC (no inverse roles, no labeled role
inclusions). -/
def Ontology.IsALC {ConceptName : Type u} {RoleName : Type v} {Level : Type l}
    (O : Ontology ConceptName RoleName Level) : Prop :=
  ∀ s ∈ O.statements, s.IsALC

/-- An ontology is ALCI if all its statements are ALCI (no labeled role inclusions). -/
def Ontology.IsALCI {ConceptName : Type u} {RoleName : Type v} {Level : Type l}
    (O : Ontology ConceptName RoleName Level) : Prop :=
  ∀ s ∈ O.statements, s.IsALCI

/-- An ontology is EL if all its statements are EL (EL concepts, base roles, no labeled
role inclusions). -/
def Ontology.IsEL {ConceptName : Type u} {RoleName : Type v} {Level : Type l}
    (O : Ontology ConceptName RoleName Level) : Prop :=
  ∀ s ∈ O.statements, s.IsEL

/-- An `𝔸`-interpretation: a set `levels` of abstraction levels with a refinement relation
`prec` (`L ≺ L'`: `L` is finer than `L'`), one ALCI interpretation `interp L` per level,
and a partial refinement function `rho` mapping an object `d` of level `L'` and a finer
level `L` to an `L`-ensemble `ρ_L(d)`, a nonempty tuple of objects of level `L`.

- `prec` is an arbitrary relation, restricted to `levels × levels` by `prec_mem`: every
  `≺`-edge has both ends present, so the tree/DAG checks see all edges.
- `inverseCorrect` holds only on `levels`: for each `L ∈ levels` and role name `r`,
  `.inv r` is interpreted as the converse of `.name r`.
- `rho_mem`: every defined ensemble has both levels present with `L ≺ L'`.
- `rho_nonempty`: every defined ensemble is nonempty.
- `ensembleUnique` (condition (∗), per coarser level): for each level `L ∈ levels`, each
  coarser level `L'` and each object `d` of level `L`, if `d` occurs in the `L`-ensembles
  of `d₁` and `d₂` (both of level `L'`), then `d₁ = d₂`. Under a tree this is equivalent
  to global uniqueness (each non-root level has one parent; the root has none); under a DAG it
  permits ensembles from different coarser levels to overlap, as the source requires.

Domains are per-level types. The paper's pairwise disjoint domains are modelled by level-tagged
pairs `(L, d)` with `d` in the domain of `L`; the domain types themselves need not be disjoint (all
of them may be `Unit`). The tree shape of the levels is stated separately
(`IsTreeShape`) so that the DAG variation (`IsDAGShape`) can replace it; the per-level
uniqueness above is already DAG-compatible. `Level` is intended countable (see `alchiAbs`).
-/
structure AInterpretation (ConceptName : Type u) (RoleName : Type v) (Individual : Type w)
    (Level : Type l) where
  levels : Set Level
  prec : Level → Level → Prop
  prec_mem : ∀ L L', prec L L' → L ∈ levels ∧ L' ∈ levels
  interp : Level → ALC.Interpretation.{u, v, w, d} ConceptName (Role RoleName) Individual
  inverseCorrect : ∀ L ∈ levels, ∀ r : RoleName,
    Cslib.Frame.DiagonalInverse (interp L).modal.toFrame (.name r) (.inv r)
  rho : (L' : Level) → (interp L').Domain → (L : Level) → Option (List (interp L).Domain)
  rho_mem : ∀ (L' : Level) (d : (interp L').Domain) (L : Level)
    (ens : List (interp L).Domain),
    rho L' d L = some ens → L ∈ levels ∧ L' ∈ levels ∧ prec L L'
  rho_nonempty : ∀ (L' : Level) (d : (interp L').Domain) (L : Level)
    (ens : List (interp L).Domain), rho L' d L = some ens → ens ≠ []
  ensembleUnique : ∀ L ∈ levels, ∀ (L' : Level) (d₁ d₂ : (interp L').Domain)
    (d : (interp L).Domain),
      (∃ ens, rho L' d₁ L = some ens ∧ d ∈ ens) →
      (∃ ens, rho L' d₂ L = some ens ∧ d ∈ ens) → d₁ = d₂

/-- Tree-shaped levels: the directed graph with an edge `(L', L)` for `L ≺ L'` is a tree.
Some root in `levels` has no parent in `levels`, every other level in `levels` has a unique
parent in `levels`, and the root reaches every level in `levels` along those edges; equivalently,
every level reaches the root by following `≺` toward its parent. By `prec_mem`, all
`≺`-edges lie within `levels`, so these conditions see every edge. -/
def IsTreeShape {ConceptName : Type u} {RoleName : Type v} {Individual : Type w}
    {Level : Type l}
    (A : AInterpretation.{u, v, w, d, l} ConceptName RoleName Individual Level) : Prop :=
  ∃ root ∈ A.levels,
    (∀ P ∈ A.levels, ¬ A.prec root P) ∧
      (∀ L ∈ A.levels, L ≠ root → ∃! P, P ∈ A.levels ∧ A.prec L P) ∧
      ∀ L ∈ A.levels,
        Relation.ReflTransGen (fun X Y => X ∈ A.levels ∧ Y ∈ A.levels ∧ A.prec X Y) L root

/-- DAG-shaped levels (the DAG semantics variation): the directed graph with an edge `(L', L)`
for `L ≺ L'` is acyclic over `levels`. Together with the per-coarser-level `ensembleUnique`
in `AInterpretation` (which permits ensembles from different coarser levels to overlap),
this captures the source's DAG semantics; swapping `IsTreeShape` for this predicate gives
the variation. By `prec_mem`, all `≺`-edges lie within `levels`. -/
def IsDAGShape {ConceptName : Type u} {RoleName : Type v} {Individual : Type w}
    {Level : Type l}
    (A : AInterpretation.{u, v, w, d, l} ConceptName RoleName Individual Level) : Prop :=
  ∀ L ∈ A.levels,
    ¬ Relation.TransGen (fun X Y => X ∈ A.levels ∧ Y ∈ A.levels ∧ A.prec Y X) L L

/-- Repetition-free ensembles: every defined ensemble is a tuple without repeated elements
(`List.Nodup`). This is the ensemble-side auxiliary condition for the repetition-free
semantics variation; the full variation additionally restricts abstraction statements to
repetition-free query answers (repetitive answers may be ignored), which is not separately
formalized here. -/
def AInterpretation.IsRepetitionFree {ConceptName : Type u} {RoleName : Type v}
    {Individual : Type w} {Level : Type l}
    (A : AInterpretation.{u, v, w, d, l} ConceptName RoleName Individual Level) : Prop :=
  ∀ (L' : Level) (d : (A.interp L').Domain) (L : Level)
    (ens : List (A.interp L).Domain), A.rho L' d L = some ens → ens.Nodup

/-- The extension of a role `R` at a level interpretation `I`:
`{(a, b) | (a, b) ∈ diagonal of R}`, i.e. `{p | I.modal.toFrame.diagonal R p.1 p.2}`. -/
def roleExtension {ConceptName : Type u} {RoleName : Type v} {Individual : Type w}
    (I : ALC.Interpretation.{u, v, w,
      d} ConceptName (Role RoleName) Individual) (R : Role RoleName) :
    Set (I.Domain × I.Domain) :=
  {p | I.modal.toFrame.diagonal R p.1 p.2}

/-- The extension of an ALCI concept `C` at a level interpretation `I`:
`{x | x satisfies C}`, i.e. `{x | Satisfies I.modal x C}`. -/
def conceptExtension {ConceptName : Type u} {RoleName : Type v} {Individual : Type w}
    (I : ALC.Interpretation.{u, v, w, d} ConceptName (Role RoleName) Individual)
    (C : ALCIConcept ConceptName RoleName) : Set I.Domain :=
  {x | Satisfies I.modal x C}

/-- Satisfaction of a query atom under an assignment `σ` of domain elements to variables:
a concept atom `C(x)` holds iff `σ x ∈ C^I` (i.e. `σ x ∈ conceptExtension I C`); a role
atom `r(x, y)` holds iff `(σ x, σ y) ∈ r^I`
(i.e. `(σ x, σ y) ∈ roleExtension I (.name r)`). -/
def AtomHolds {ConceptName : Type u} {RoleName : Type v} {Individual : Type w}
    (I : ALC.Interpretation.{u, v, w, d} ConceptName (Role RoleName) Individual) (σ : ℕ →
      I.Domain) :
    DLAtom ConceptName RoleName → Prop
  | .concept C x => σ x ∈ conceptExtension I C
  | .role r x y => (σ x, σ y) ∈ roleExtension I (.name r)

/-- The answers of a query in an interpretation, read as a database with the unary relation
`C^I` for each concept `C` occurring in `q` and the binary relation `r^I` for each role name:
the tuples of elements to which some assignment satisfying every atom maps the answer
variables. This follows `WithConstants.answers` (`∃ σ, satisfies ∧ head.map σ = t`); it is
stated natively because `DB` requires finite fact sets while interpretation domains and
extensions may be infinite. -/
def queryAnswers {ConceptName : Type u} {RoleName : Type v} {Individual : Type w}
    (I : ALC.Interpretation.{u, v, w, d} ConceptName (Role RoleName) Individual)
    (q : DLQuery ConceptName RoleName) : Set (List I.Domain) :=
  {t | ∃ σ : ℕ → I.Domain, (∀ a ∈ q.atoms, AtomHolds I σ a) ∧ q.answerVars.map σ = t}

/-- The satisfaction and satisfiability notions of `ALCHI^abs`, as data: an arbitrary
statement-satisfaction predicate `models` (an `𝔸`-interpretation and a statement to `Prop`)
and an arbitrary ontology/concept/level satisfiability predicate `satisfiable`. The structure
itself imposes no semantic laws; `alchiAbs` separately requires the seven defining
equivalences below. -/
structure ALCHIAbsSemantics (ConceptName : Type u) (RoleName : Type v) (Individual : Type w)
    (Level : Type l) where
  models : AInterpretation.{u, v, w, d, l} ConceptName RoleName Individual Level →
    Statement ConceptName RoleName Level → Prop
  satisfiable : Ontology ConceptName RoleName Level → ALCIConcept ConceptName RoleName →
    Level → Prop

/-- An `𝔸`-interpretation is a model of an ontology if it satisfies all its statements. -/
def IsModel {ConceptName : Type u} {RoleName : Type v} {Individual : Type w} {Level : Type l}
    (s : ALCHIAbsSemantics.{u, v, w, d, l} ConceptName RoleName Individual Level)
    (A : AInterpretation.{u, v, w, d, l} ConceptName RoleName Individual Level)
    (O : Ontology ConceptName RoleName Level) : Prop :=
  ∀ st ∈ O.statements, s.models A st

/-- **Description logics with abstraction and refinement.** `ALCHI^abs` describes a domain at
several levels of abstraction organized in a tree: each level carries an ordinary ALCI
interpretation, and refinement and abstraction statements relate an object on a coarser level
to an ensemble of objects on a finer level described by a conjunctive query. `s.models`
satisfies the seven clauses below: labeled concept and role inclusions hold at their level,
which must be present; concept and role refinements and abstractions hold when the finer
level precedes the coarser one (both present by `prec_mem`) and every instance (respectively,
every query answer) refines to an ensemble answer (respectively, abstracts from an instance)
via the refinement function; and `s.satisfiable O C L` holds exactly when some tree-shaped
model of `O` realizes `C` at `L`.

Roles are role names or their inverses, interpreted as converses (`inverseCorrect` on present
levels); ALCI concepts are `ALCI.Concept`, over the roles `ALCQIO.Role`. Queries are
finite conjunctions of concept atoms with possibly compound concepts and role atoms with role
names. Ontologies are finite sets of well-formed statements: full queries (every atom variable
an answer variable and every answer variable occurring in an atom), connected in abstractions,
role queries of the form `C₁(x) ∧ R(x, y) ∧ C₂(y)`, and ensemble splits `0 < nx < length`
(both ensembles nonempty); `nx` splits a role statement's answer variables into the two
ensembles. `Fragment` and `Ontology.InFragment` give the `[cr]`, `[ca]`, `[rr]` and `[ra]`
fragments. The `ALC^abs`, `ALCI^abs` and `EL^abs` variants are the ontologies satisfying
`Ontology.IsALC` (no inverse roles, no labeled role inclusions), `Ontology.IsALCI` (no labeled
role inclusions) and `Ontology.IsEL` (EL concepts via `IsELConcept` with base roles only, no
labeled role inclusions); `IsEL` is the same EL predicate over role-name concepts. `Level` is
countable, as the source's fixed level set.

The file also provides auxiliary conditions for the three variations:
`AInterpretation.IsRepetitionFree` (repetition-free ensembles; the full variation additionally
ignores repetitive query answers in abstractions), `Statement.WellFormedQuantified`
(quantified variables: fullness dropped, connectedness and `nx` bounds kept) and `IsDAGShape`
(DAG levels, DAG-compatible via per-coarser-level `ensembleUnique`). Domains are per-level
types, and level-tagged pairs `(L, d)` model the paper's pairwise disjoint domains; the tree shape
is separated from `AInterpretation` so that the DAG variation can replace it.

Source: C. Lutz and L. Schulze, "Description logics with abstraction and refinement", in
Proceedings of the 20th International Conference on Principles of Knowledge Representation
and Reasoning (KR 2023), 2023, pp. 492–501, https://doi.org/10.24963/kr.2023/48, Section 3,
and arXiv:2306.03717v3, https://arxiv.org/abs/2306.03717v3, Sections 2 and 6.2–6.4. -/
public def_wanted alchiAbs (ConceptName : Type u) (RoleName : Type v) (Individual : Type w)
    (Level : Type l) [Countable Level] :
    { s : ALCHIAbsSemantics.{u, v, w, d, l} ConceptName RoleName Individual Level //
      (∀ (A : AInterpretation.{u, v, w, d, l} ConceptName RoleName Individual Level)
        (C D : ALCIConcept ConceptName RoleName) (L : Level),
        s.models A (.labeledCI C D L) ↔
          L ∈ A.levels ∧
            conceptExtension (A.interp L) C ⊆ conceptExtension (A.interp L) D) ∧
      (∀ (A : AInterpretation.{u, v, w, d, l} ConceptName RoleName Individual Level)
        (R S : Role RoleName) (L : Level),
        s.models A (.labeledRI R S L) ↔
          L ∈ A.levels ∧
            roleExtension (A.interp L) R ⊆ roleExtension (A.interp L) S) ∧
      (∀ (A : AInterpretation.{u, v, w, d, l} ConceptName RoleName Individual Level) (L : Level)
        (q : DLQuery ConceptName RoleName) (L' : Level)
        (C : ALCIConcept ConceptName RoleName),
        s.models A (.conceptRefinement L q L' C) ↔
          A.prec L L' ∧
            ∀ d ∈ conceptExtension (A.interp L') C,
              ∃ e ∈ queryAnswers (A.interp L) q, A.rho L' d L = some e) ∧
      (∀ (A : AInterpretation.{u, v, w, d, l} ConceptName RoleName Individual Level) (L' : Level)
        (C : ALCIConcept ConceptName RoleName) (L : Level)
        (q : DLQuery ConceptName RoleName),
        s.models A (.conceptAbstraction L' C L q) ↔
          A.prec L L' ∧
            ∀ e ∈ queryAnswers (A.interp L) q,
              ∃ d ∈ conceptExtension (A.interp L') C, A.rho L' d L = some e) ∧
      (∀ (A : AInterpretation.{u, v, w, d, l} ConceptName RoleName Individual Level) (L : Level)
        (q : DLQuery ConceptName RoleName) (nx : ℕ) (L' : Level)
        (qR : DLQuery ConceptName RoleName),
        s.models A (.roleRefinement L q nx L' qR) ↔
          A.prec L L' ∧
            ∀ d₁ d₂ : (A.interp L').Domain, [d₁, d₂] ∈ queryAnswers (A.interp L') qR →
              ∃ e₁ e₂ : List (A.interp L).Domain, e₁.length = nx ∧
                e₁ ++ e₂ ∈ queryAnswers (A.interp L) q ∧
                A.rho L' d₁ L = some e₁ ∧ A.rho L' d₂ L = some e₂) ∧
      (∀ (A : AInterpretation.{u, v, w, d, l} ConceptName RoleName Individual Level) (L' : Level)
        (R : Role RoleName) (L : Level) (q : DLQuery ConceptName RoleName) (nx : ℕ),
        s.models A (.roleAbstraction L' R L q nx) ↔
          A.prec L L' ∧
            ∀ e₁ e₂ : List (A.interp L).Domain, e₁.length = nx →
              e₁ ++ e₂ ∈ queryAnswers (A.interp L) q →
              ∃ d₁ d₂ : (A.interp L').Domain,
                (d₁, d₂) ∈ roleExtension (A.interp L') R ∧
                A.rho L' d₁ L = some e₁ ∧ A.rho L' d₂ L = some e₂) ∧
      (∀ (O : Ontology ConceptName RoleName Level)
        (C : ALCIConcept ConceptName RoleName) (L : Level),
        s.satisfiable O C L ↔
          ∃ A : AInterpretation.{u, v, w, d, l} ConceptName RoleName Individual Level,
            IsModel s A O ∧ IsTreeShape A ∧ L ∈ A.levels ∧
              ∃ x : (A.interp L).Domain, x ∈ conceptExtension (A.interp L) C) }

end WantedExt.Logic.ALCHIAbsWanted
