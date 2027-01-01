/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.CTL.Basic
public import CSLibExt.Logics.Modal.ALC
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Finite.Defs

/-!
# Concepts of branching-time ALC and EL

`branchingTimeConcepts` gives each fragment its own syntax. `FragmentConcept.expand`
interprets the selected primitive operators in the full grammar, where `BranchingConcept.ofALC`
and `BranchingConcept.ofCTL` also take their values. The latter is a syntactic translation:
it expands universal until and does not assert equivalence on systems with deadlocks.
-/

@[expose] public section

namespace MathlibExt.Logic.BranchingTimeConceptsWanted

universe u v

/-- Full branching-time ALC syntax over concept names and roles, with `⊤`, atoms, negation,
conjunction, existential role restriction, and the temporal primitives `EX`, `EG`, and `EU`. -/
inductive BranchingConcept (ConceptName : Type u) (Role : Type v) : Type (max u v) where
  | top : BranchingConcept ConceptName Role
  | atom (A : ConceptName) : BranchingConcept ConceptName Role
  | not (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role
  | and (C D : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role
  | existsRole (r : Role) (C : BranchingConcept ConceptName Role) :
    BranchingConcept ConceptName Role
  | existsNext (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role
  | existsGlobally (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role
  | existsUntil (C D : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role

namespace BranchingConcept

/-- The bottom concept `⊥` abbreviates `¬⊤`. -/
def bot (ConceptName : Type u) (Role : Type v) : BranchingConcept ConceptName Role :=
  .not .top

/-- Disjunction `C ⊔ D` abbreviates `¬(¬C ⊓ ¬D)`. -/
def or {ConceptName : Type u} {Role : Type v}
    (C D : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .not (.and (.not C) (.not D))

/-- Universal role restriction `∀r.C` abbreviates `¬∃r.¬C`. -/
def forallRole {ConceptName : Type u} {Role : Type v}
    (r : Role) (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .not (.existsRole r (.not C))

/-- Existential eventuality `EF C` abbreviates `E[⊤ U C]`. -/
def existsFinally {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .existsUntil .top C

/-- The universal global modality `AG C` abbreviates `¬EF ¬C`. -/
def forallGlobally {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .not (existsFinally (.not C))

/-- Universal eventuality `AF C` abbreviates `¬EG ¬C`. -/
def forallFinally {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .not (.existsGlobally (.not C))

/-- Universal until `A[C U D]` abbreviates `¬E[¬D U (¬C ⊓ ¬D)] ⊓ ¬EG ¬D`. -/
def forallUntil {ConceptName : Type u} {Role : Type v}
    (C D : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .and (.not (.existsUntil (.not D) (.and (.not C) (.not D))))
    (.not (.existsGlobally (.not D)))

/-- Strict existential globally `EG^< C` abbreviates `EX EG C`. -/
def existsGloballyStrict {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .existsNext (.existsGlobally C)

/-- Strict existential until `E[C U^< D]` abbreviates `EX E[C U D]`. -/
def existsUntilStrict {ConceptName : Type u} {Role : Type v}
    (C D : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .existsNext (.existsUntil C D)

/-- Strict existential eventuality `EF^< C` abbreviates `EX EF C`. -/
def existsFinallyStrict {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .existsNext (existsFinally C)

/-- Strict universal globally `AG^< C` abbreviates `¬EF^< ¬C`. -/
def forallGloballyStrict {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .not (existsFinallyStrict (.not C))

/-- Strict universal eventuality `AF^< C` abbreviates `¬EG^< ¬C`. -/
def forallFinallyStrict {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .not (existsGloballyStrict (.not C))

end BranchingConcept

/-- Temporal operators selectable as primitives: `EX`, `EG`, `EU`, `EF`, `AG`, `AF`, and
strict variants of all but `EX`. -/
inductive TemporalOp where
  | ex | eg | eu | ef | ag | af | efStrict | agStrict | egStrict | euStrict | afStrict

/-- Full branching-time ALC or an EL or ALC fragment with a chosen set of temporal operators. -/
inductive Fragment where
  | full : Fragment
  | el (Ops : Set TemporalOp) : Fragment
  | alc (Ops : Set TemporalOp) : Fragment

/-- The primitive temporal operators: `EX`, `EG`, and `EU` for the full grammar, and the
selected set for an EL or ALC fragment. -/
def Fragment.ops : Fragment → Set TemporalOp
  | .full => {TemporalOp.ex, TemporalOp.eg, TemporalOp.eu}
  | .el Ops => Ops
  | .alc Ops => Ops

/-- Negation is available in the full grammar and every ALC fragment, but in no EL fragment. -/
def Fragment.HasNegation : Fragment → Prop
  | .full => True
  | .el _ => False
  | .alc _ => True

/-- Concepts built from `⊤`, atoms, conjunction, and existential role restriction, with negation
when `f.HasNegation` holds and a distinct constructor for each temporal operator in `f.ops`. -/
inductive FragmentConcept (ConceptName : Type u) (Role : Type v) (f : Fragment) :
    Type (max u v) where
  | top : FragmentConcept ConceptName Role f
  | atom (A : ConceptName) : FragmentConcept ConceptName Role f
  | not (h : f.HasNegation) (C : FragmentConcept ConceptName Role f) :
    FragmentConcept ConceptName Role f
  | and (C D : FragmentConcept ConceptName Role f) : FragmentConcept ConceptName Role f
  | existsRole (r : Role) (C : FragmentConcept ConceptName Role f) :
    FragmentConcept ConceptName Role f
  | ex (h : TemporalOp.ex ∈ f.ops) (C : FragmentConcept ConceptName Role f) :
    FragmentConcept ConceptName Role f
  | eg (h : TemporalOp.eg ∈ f.ops) (C : FragmentConcept ConceptName Role f) :
    FragmentConcept ConceptName Role f
  | eu (h : TemporalOp.eu ∈ f.ops) (C D : FragmentConcept ConceptName Role f) :
    FragmentConcept ConceptName Role f
  | ef (h : TemporalOp.ef ∈ f.ops) (C : FragmentConcept ConceptName Role f) :
    FragmentConcept ConceptName Role f
  | ag (h : TemporalOp.ag ∈ f.ops) (C : FragmentConcept ConceptName Role f) :
    FragmentConcept ConceptName Role f
  | af (h : TemporalOp.af ∈ f.ops) (C : FragmentConcept ConceptName Role f) :
    FragmentConcept ConceptName Role f
  | efStrict (h : TemporalOp.efStrict ∈ f.ops) (C : FragmentConcept ConceptName Role f) :
    FragmentConcept ConceptName Role f
  | agStrict (h : TemporalOp.agStrict ∈ f.ops) (C : FragmentConcept ConceptName Role f) :
    FragmentConcept ConceptName Role f
  | egStrict (h : TemporalOp.egStrict ∈ f.ops) (C : FragmentConcept ConceptName Role f) :
    FragmentConcept ConceptName Role f
  | euStrict (h : TemporalOp.euStrict ∈ f.ops) (C D : FragmentConcept ConceptName Role f) :
    FragmentConcept ConceptName Role f
  | afStrict (h : TemporalOp.afStrict ∈ f.ops) (C : FragmentConcept ConceptName Role f) :
    FragmentConcept ConceptName Role f

namespace FragmentConcept

/-- Translate a fragment concept into the full grammar, expanding derived temporal operators
and discarding the proofs that the fragment permits each constructor. -/
def expand {ConceptName : Type u} {Role : Type v} {f : Fragment} :
    FragmentConcept ConceptName Role f → BranchingConcept ConceptName Role
  | .top => .top
  | .atom A => .atom A
  | .not _ C => .not C.expand
  | .and C D => .and C.expand D.expand
  | .existsRole r C => .existsRole r C.expand
  | .ex _ C => .existsNext C.expand
  | .eg _ C => .existsGlobally C.expand
  | .eu _ C D => .existsUntil C.expand D.expand
  | .ef _ C => BranchingConcept.existsFinally C.expand
  | .ag _ C => BranchingConcept.forallGlobally C.expand
  | .af _ C => BranchingConcept.forallFinally C.expand
  | .efStrict _ C => BranchingConcept.existsFinallyStrict C.expand
  | .agStrict _ C => BranchingConcept.forallGloballyStrict C.expand
  | .egStrict _ C => BranchingConcept.existsGloballyStrict C.expand
  | .euStrict _ C D => BranchingConcept.existsUntilStrict C.expand D.expand
  | .afStrict _ C => BranchingConcept.forallFinallyStrict C.expand

end FragmentConcept

namespace BranchingConcept

variable {A : Type u} {R : Type v}

/-- Translate ALC into the full grammar, expanding falsity and disjunction and mapping each
role modality to existential restriction on its sole argument. -/
def ofALC : Cslib.Logic.Modal.ALC.Concept A R → BranchingConcept A R
  | .atom a => .atom a
  | .false => bot A R
  | .not C => .not (ofALC C)
  | .or C D => .or (ofALC C) (ofALC D)
  | .triangle r Cs => .existsRole r (ofALC (Cs PUnit.unit))

/-- Translate CTL formulas into the full grammar, expanding universal until via `forallUntil`
and preserving all other constructors. -/
def ofCTL : Cslib.CTL.Formula A → BranchingConcept A R
  | .atom a => .atom a
  | .top => .top
  | .not φ => .not (ofCTL φ)
  | .and φ ψ => .and (ofCTL φ) (ofCTL ψ)
  | .existsNext φ => .existsNext (ofCTL φ)
  | .existsUntil φ ψ => .existsUntil (ofCTL φ) (ofCTL ψ)
  | .existsGlobally φ => .existsGlobally (ofCTL φ)
  | .forallUntil φ ψ => .forallUntil (ofCTL φ) (ofCTL ψ)

end BranchingConcept

/-- A carrier equivalent to the syntax of `f`, with ALC and CTL translations into the full
language. Both agree with fragment expansion on atoms, and the CTL translation preserves
`EF` and `AG`. -/
structure Grammar (A : Type u) (R : Type v) (f : Fragment) where
  raw : Type (max u v)
  syntaxEquiv : raw ≃ FragmentConcept A R f
  alc : Cslib.Logic.Modal.ALC.Concept A R → BranchingConcept A R
  ctl : Cslib.CTL.Formula A → BranchingConcept A R
  atom : ∀ a, alc (.atom a) = (FragmentConcept.atom (f := f) a).expand ∧
    ctl (.atom a) = (FragmentConcept.atom (f := f) a).expand
  ef : ∀ φ, ctl φ.existsFinally = (ctl φ).existsFinally
  ag : ∀ φ, ctl φ.forallGlobally = (ctl φ).forallGlobally

/-- The grammar with carrier `FragmentConcept A R f`, the identity equivalence, and the
translations `BranchingConcept.ofALC` and `BranchingConcept.ofCTL`. -/
def grammar (A : Type u) (R : Type v) (f : Fragment) : Grammar A R f where
  raw := FragmentConcept A R f
  syntaxEquiv := Equiv.refl _
  alc := BranchingConcept.ofALC
  ctl := BranchingConcept.ofCTL
  atom _ := ⟨rfl, rfl⟩
  ef _ := rfl
  ag _ := rfl

/-- **Concepts of branching-time ALC and EL.** Fix countably infinite sets of concept names
`ConceptName` and role names `Role`, with the roles partitioned by `isRigid` into countably infinite
rigid (`isRigid r = true`) and local (`isRigid r = false`) names. A `CTL_ALC` concept
(`BranchingConcept`) is generated by `⊤`, concept names `A`, negation `¬C`, conjunction `C ⊓ D`,
existential role restriction `∃r.C`, and the CTL existential constructors `EX C`, `EG C` and
`E[C U D]`. Abbreviations: `⊥ = ¬⊤`, disjunction `¬(¬C ⊓ ¬D)`, universal restriction
`∀r.C = ¬∃r.¬C`, `EF C = E[⊤ U C]`, `AG C = ¬EF ¬C` and, with the source's definition,
`AF C = ¬EG ¬C`; existential until is primitive while universal until is the abbreviation
`A[C U D] = ¬E[¬D U (¬C ⊓ ¬D)] ⊓ ¬EG ¬D` (`forallUntil`). The strict versions of existential until
and `EG` apply `EX` before the non-strict operator: `EG^< C = EX EG C` and
`E[C U^< D] = EX E[C U D]`, with the derived strict eventually `EF^< C = EX EF C`; separately,
`AG^< C = ¬EF^< ¬C` and `AF^< C = ¬EG^< ¬C`. The `EF`/`AG` abbreviations follow
`Cslib.CTL.Formula.existsFinally` and `Cslib.CTL.Formula.forallGlobally`; `AF` uses the source's
`¬EG¬` form rather than the linked CTL grammar's `A[⊤ U ·]`, and universal until uses the source's
formula rather than that grammar's primitive `forallUntil`. In a fragment, the superscript lists its
only temporal constructors, possibly an operator that is an abbreviation in full `CTL_ALC`:
`Fragment.full` is full `CTL_ALC`, `Fragment.alc Ops` keeps the ALC Boolean and role constructors
with only the selected temporal operators `Ops`, and in `CTL_EL` fragments (`Fragment.el Ops`)
concepts use only names, `⊤`, conjunction, existential restriction and the selected operators `Ops`,
with no negation, disjunction or universal restriction. A fragment has its own syntax,
`FragmentConcept f`, with a distinct constructor for each temporal operator, available exactly when
the operator is selected (`f.ops`), so each selected operator is a primitive of its fragment, with
the source's meaning, even where it is an abbreviation in full `CTL_ALC`; that meaning is the
separate translation `FragmentConcept.expand` into full `CTL_ALC`. `branchingTimeConcepts f` is the
type of concepts of fragment `f`, those generated by its constructors, up to equivalence with
`FragmentConcept f`.

Sources: V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, "Lightweight Description Logics and
Branching Time: a Troublesome Marriage," KR 2014, AAAI Press,
https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf, pp. 2-5. -/
public def branchingTimeConcepts (ConceptName : Type u) (Role : Type v)
    [Countable ConceptName] [Infinite ConceptName]
    [Countable Role] [Infinite Role]
    (isRigid : Role → Bool)
    [Countable { r : Role // isRigid r = true }]
    [Infinite { r : Role // isRigid r = true }]
    [Countable { r : Role // isRigid r = false }]
    [Infinite { r : Role // isRigid r = false }]
    (f : Fragment) :
    { T : Type (max u v) // Nonempty (T ≃ FragmentConcept ConceptName Role f) } :=
  let g := grammar ConceptName Role f
  ⟨g.raw, ⟨g.syntaxEquiv⟩⟩

end MathlibExt.Logic.BranchingTimeConceptsWanted
