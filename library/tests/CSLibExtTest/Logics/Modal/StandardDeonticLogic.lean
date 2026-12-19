/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.StandardDeonticLogic

/-! # Tests for standard deontic logic -/

namespace Cslib.Modal.StandardDeonticLogicTests

variable {Atom : Type} (p q : Formula Atom)

-- NC really is a member of the Hilbert logic, with permission expanded.
example : Formula.imp p.box p.neg.box.neg ∈ standardDeonticLogic :=
  Derivable.extra (Λ := Axioms.KD) ⟨p, rfl⟩

-- The no-conflict *axiom* gives an actual local contradiction from these two premises.
example : Deduces Axioms.KD {p.box, p.neg.box} .bot := by
  have hD : Derivable Axioms.KD (Formula.axiomD p) := .extra ⟨p, rfl⟩
  exact .mp (.mp (.thm hD) (.hyp (by simp))) (.hyp (by simp))

example : (.box (.top : Formula Atom)) ∈ standardDeonticLogic := Derivable.box_top
example : (.neg (.box (.bot : Formula Atom))) ∈ standardDeonticLogic := Derivable.neg_box_bot_KD
example : Formula.imp (p.and q).box (p.box.and q.box) ∈ standardDeonticLogic :=
  Derivable.box_and_imp p q
example (h : Formula.imp p q ∈ standardDeonticLogic) :
    Formula.imp p.box q.box ∈ standardDeonticLogic := Derivable.box_imp_box h

example (h : p.iff q ∈ standardDeonticLogic) : p.box.iff q.box ∈ standardDeonticLogic :=
  Derivable.box_iff_box h

-- KD strictly extends K: `¬□⊥` fails at a world with no successors.
example : ¬Derivable Axioms.K (.neg (.box (.bot : Formula Atom))) := by
  let M : KripkeModel Unit Atom :=
    { nonempty_world := ⟨()⟩, rel := fun _ _ ↦ False, valuation := fun _ _ ↦ False }
  exact fun h ↦ h.valid_K (M := M) () (fun _ hv ↦ hv.elim)

example (a : Atom) : (.box (Formula.axiomT (.atom a))) ∉ standardDeonticLogic :=
  not_derivable_box_axiomT_atom_KD a

-- A nonreflexive root sees only a reflexive world. T fails at the root but boxed T is valid.
private def rootAndLoop : KripkeModel Bool Unit where
  nonempty_world := ⟨false⟩
  rel _ v := v = true
  valuation w _ := w = true

example : ¬rootAndLoop.Valid (Formula.axiomT (.atom ())) := by
  intro h
  exact Bool.noConfusion (h false (fun _ hv ↦ hv))

example (φ : Formula Unit) : rootAndLoop.Valid (.box (Formula.axiomT φ)) :=
  rootAndLoop.valid_box_axiomT_of_secondarySerial (fun hv ↦ hv) φ

example (φ : Formula Unit) (h : φ ∈ standardDeonticLogic) : rootAndLoop.Valid φ :=
  Derivable.valid_KD (fun _ ↦ ⟨true, rfl⟩) h

end Cslib.Modal.StandardDeonticLogicTests
