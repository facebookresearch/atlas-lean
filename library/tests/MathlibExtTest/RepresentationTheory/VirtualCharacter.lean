/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.VirtualCharacter

/-!
# Tests for virtual characters
-/

open BurnsidePaqb WantedExt.RepresentationTheory.VirtualRepresentationWanted

variable (G : Type) [Group G] [Fintype G]

example (a : Irr G → ℤ) (g h : G) :
    (virtualCharacter G a).val (h * g * h⁻¹) = (virtualCharacter G a).val g :=
  (virtualCharacter G a).property.1 g h

example (g : G) : (virtualCharacter G 0).val g = 0 := by
  rw [(virtualCharacter G 0).property.2]
  simp

-- The negative of the trivial representation has constant character -1.
open scoped Classical in
example (g : G) :
    (virtualCharacter G (fun c => if c = Irr.triv G then -1 else 0)).val g = -1 := by
  rw [(virtualCharacter G _).property.2]
  simp [Irr.charFun_triv]

open scoped Classical in
/-- The trivial virtual character satisfies the criterion and yields a simple representation. -/
example : ∃ V : FDRep ℂ G, CategoryTheory.Simple V ∧ V.character = fun _ => 1 := by
  have hvirt : (fun _ : G => (1 : ℂ)) ∈ Set.range (fun a => (virtualCharacter G a).val) := by
    refine ⟨fun c => if c = Irr.triv G then 1 else 0, funext fun g => ?_⟩
    simp [(virtualCharacter G _).property.2, Irr.charFun_triv]
  obtain ⟨c, hc⟩ := CharacterTheory.eq_charFun_of_virtualCharacter_norm_one hvirt (by simp)
    (by simp [Nat.card_eq_fintype_card, Fintype.card_ne_zero])
  exact ⟨_, (Irr.repBundle G c).property, (Irr.charFun_repBundle G c).trans hc.symm⟩

#print axioms WantedExt.RepresentationTheory.VirtualRepresentationWanted.virtualCharacter
#print axioms CharacterTheory.eq_charFun_of_virtualCharacter_norm_one
