/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.BranchingTimeConcepts

/-! # Tests for branching-time ALC and EL concepts -/

open MathlibExt.Logic.BranchingTimeConceptsWanted
open BranchingConcept (ofALC ofCTL)

universe u v

variable {ConceptName : Type u} {Role : Type v}

/-- A fragment's carrier is its raw syntax, not its image under expansion. -/
example [Countable ConceptName] [Infinite ConceptName] [Countable Role] [Infinite Role]
    (isRigid : Role → Bool)
    [Countable { r : Role // isRigid r = true }] [Infinite { r : Role // isRigid r = true }]
    [Countable { r : Role // isRigid r = false }] [Infinite { r : Role // isRigid r = false }]
    (f : Fragment) :
    (branchingTimeConcepts ConceptName Role isRigid f).val = FragmentConcept ConceptName Role f :=
  rfl

/-- Even when both are selected, `EF A` and `E[⊤ U A]` are different terms. -/
example (A : ConceptName) :
    FragmentConcept.ef (Role := Role) (f := .el {TemporalOp.ef, TemporalOp.eu}) (Or.inl rfl)
        (.atom A) ≠
      FragmentConcept.eu (Role := Role) (f := .el {TemporalOp.ef, TemporalOp.eu}) (Or.inr rfl)
        .top (.atom A) := by
  intro h
  cases h

/-- These different terms have the same expansion. -/
example (A : ConceptName) :
    (FragmentConcept.ef (Role := Role) (f := .el {TemporalOp.ef, TemporalOp.eu}) (Or.inl rfl)
        (.atom A)).expand =
      (FragmentConcept.eu (Role := Role) (f := .el {TemporalOp.ef, TemporalOp.eu}) (Or.inr rfl)
        .top (.atom A)).expand :=
  rfl

/-- Strict `AF` can be primitive in EL even though its expansion uses negation. -/
example (A : ConceptName) :
    (FragmentConcept.afStrict (Role := Role) (f := .el {TemporalOp.afStrict}) rfl
        (.atom A)).expand =
      .not (.existsNext (.existsGlobally (.not (.atom A)))) :=
  rfl

/-- Selecting strict `AF` alone does not admit ordinary `AF`. -/
example : TemporalOp.af ∉ (Fragment.el {TemporalOp.afStrict}).ops := fun h =>
  TemporalOp.noConfusion (h : TemporalOp.af = TemporalOp.afStrict)

/-- No choice of temporal operators admits EL negation. -/
example (ops : Set TemporalOp) : ¬ (Fragment.el ops).HasNegation := id

/-- Strict `EF` takes one step before the eventuality. -/
example (C : BranchingConcept ConceptName Role) :
    C.existsFinallyStrict = .existsNext (.existsUntil .top C) := rfl

/-- The ALC role modality is existential restriction on its sole argument. -/
example (r : Role) (A : ConceptName) :
    ofALC (R := Role) (.triangle r fun _ => .atom A) = .existsRole r (.atom A) := rfl

/-- CTL's primitive universal until expands into existential until and globally. -/
example (φ ψ : Cslib.CTL.Formula ConceptName) :
    ofCTL (R := Role) (.forallUntil φ ψ) =
      .and (.not (.existsUntil (.not (ofCTL ψ)) (.and (.not (ofCTL φ)) (.not (ofCTL ψ)))))
        (.not (.existsGlobally (.not (ofCTL ψ)))) := rfl

/-- The translations agree on atoms. -/
example (A : ConceptName) : ofALC (R := Role) (.atom A) = ofCTL (.atom A) :=
  let h := (grammar ConceptName Role .full).atom A
  h.1.trans h.2.symm

/-- Translating `EF` commutes with expansion. -/
example (φ : Cslib.CTL.Formula ConceptName) :
    ofCTL (R := Role) φ.existsFinally = (ofCTL φ).existsFinally :=
  (grammar ConceptName Role .full).ef φ

/-- Translating `AG` commutes with expansion. -/
example (φ : Cslib.CTL.Formula ConceptName) :
    ofCTL (R := Role) φ.forallGlobally = (ofCTL φ).forallGlobally :=
  (grammar ConceptName Role .full).ag φ
