/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Concepts of branching-time ALC and EL
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.LTS.Basic
public import CSLibExt.Foundations.Semantics.LTS.OmegaRun
public import CSLibExt.Logics.CTL.Basic
public import CSLibExt.Logics.Modal.ALC
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Finite.Defs

@[expose] public section

namespace MathlibExt.Logic.BranchingTimeConceptsWanted

universe u v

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

def bot (ConceptName : Type u) (Role : Type v) : BranchingConcept ConceptName Role :=
  .not .top

def or {ConceptName : Type u} {Role : Type v}
    (C D : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .not (.and (.not C) (.not D))

def forallRole {ConceptName : Type u} {Role : Type v}
    (r : Role) (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .not (.existsRole r (.not C))

def existsFinally {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .existsUntil .top C

def forallGlobally {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .not (existsFinally (.not C))

def forallFinally {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .not (.existsGlobally (.not C))

def forallUntil {ConceptName : Type u} {Role : Type v}
    (C D : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .and (.not (.existsUntil (.not D) (.and (.not C) (.not D))))
    (.not (.existsGlobally (.not D)))

def existsGloballyStrict {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .existsNext (.existsGlobally C)

def existsUntilStrict {ConceptName : Type u} {Role : Type v}
    (C D : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .existsNext (.existsUntil C D)

def existsFinallyStrict {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .existsNext (existsFinally C)

def forallGloballyStrict {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .not (existsFinallyStrict (.not C))

def forallFinallyStrict {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .not (existsGloballyStrict (.not C))

end BranchingConcept

inductive TemporalOp where
  | ex | eg | eu | ef | ag | af | efStrict | agStrict | egStrict | euStrict | afStrict

inductive Fragment where
  | full : Fragment
  | el (Ops : Set TemporalOp) : Fragment
  | alc (Ops : Set TemporalOp) : Fragment

def Fragment.ops : Fragment → Set TemporalOp
  | .full => {TemporalOp.ex, TemporalOp.eg, TemporalOp.eu}
  | .el Ops => Ops
  | .alc Ops => Ops

def Fragment.HasNegation : Fragment → Prop
  | .full => True
  | .el _ => False
  | .alc _ => True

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
public def_wanted branchingTimeConcepts (ConceptName : Type u) (Role : Type v)
    [Countable ConceptName] [Infinite ConceptName]
    [Countable Role] [Infinite Role]
    (isRigid : Role → Bool)
    [Countable { r : Role // isRigid r = true }]
    [Infinite { r : Role // isRigid r = true }]
    [Countable { r : Role // isRigid r = false }]
    [Infinite { r : Role // isRigid r = false }]
    (f : Fragment) :
    { T : Type (max u v) // Nonempty (T ≃ FragmentConcept ConceptName Role f) }

section Tests

variable {ConceptName : Type u} {Role : Type v}

-- In the `CTL_EL` fragment selecting `EF` and `EU`, `EF A` and `E[⊤ U A]` have distinct constructor
-- tags but equal expansions.
example (A : ConceptName) :
    FragmentConcept.ef (Role := Role) (f := .el {TemporalOp.ef, TemporalOp.eu}) (Or.inl rfl)
        (.atom A) ≠
      FragmentConcept.eu (Role := Role) (f := .el {TemporalOp.ef, TemporalOp.eu}) (Or.inr rfl)
        .top (.atom A) := by
  intro h
  cases h

example (A : ConceptName) :
    (FragmentConcept.ef (Role := Role) (f := .el {TemporalOp.ef, TemporalOp.eu}) (Or.inl rfl)
        (.atom A)).expand =
      (FragmentConcept.eu (Role := Role) (f := .el {TemporalOp.ef, TemporalOp.eu}) (Or.inr rfl)
        .top (.atom A)).expand :=
  rfl

-- The `CTL_EL` fragment whose only temporal operator is strict `AF`: strict `AF A` is one of its
-- concepts and expands to `¬EG^< ¬A`; ordinary `AF` is not selected.
example (A : ConceptName) :
    (FragmentConcept.afStrict (Role := Role) (f := .el {TemporalOp.afStrict}) rfl
        (.atom A)).expand =
      .not (.existsNext (.existsGlobally (.not (.atom A)))) :=
  rfl

example : TemporalOp.af ∉ (Fragment.el {TemporalOp.afStrict}).ops := fun h =>
  TemporalOp.noConfusion (h : TemporalOp.af = TemporalOp.afStrict)

end Tests

end MathlibExt.Logic.BranchingTimeConceptsWanted
