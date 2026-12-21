/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.ModelTheory.SetTheory.Model

/-! Finite membership structures test internal axioms, Kuratowski pairs and parameter order. -/

open FirstOrder FirstOrder.SetTheory

namespace MaterialZFCFiniteWitnessesTests

namespace FiveSets

-- The elements represent {}, {{}}, {{{}}}, {{}, {{}}}, and {{{{}}}}.
private def member (x y : Fin 5) : Prop :=
  (y = 1 ∧ x = 0) ∨ (y = 2 ∧ x = 1) ∨
    (y = 3 ∧ (x = 0 ∨ x = 1)) ∨ (y = 4 ∧ x = 2)

local instance instDecidableMember (x y : Fin 5) : Decidable (member x y) := by
  unfold member
  infer_instance

local instance instFiveSets : language.Structure (Fin 5) := structureOfRelation member

theorem foundation_holds : (Fin 5) ⊨ foundation := by
  apply realize_foundation.mpr
  change ∀ x : Fin 5, (∃ y : Fin 5, member y x) →
    ∃ y : Fin 5, member y x ∧ ∀ z : Fin 5, member z y → ¬member z x
  decide

theorem infinity_fails : ¬(Fin 5) ⊨ infinity := by
  rw [realize_infinity]
  change ¬∃ I e : Fin 5, ((∀ z : Fin 5, ¬member z e) ∧ member e I) ∧
    ∀ x : Fin 5, member x I → ∃ s : Fin 5, member s I ∧
      ∀ z : Fin 5, member z s ↔ member z x ∨ z = x
  decide

theorem finite_structure_is_not_zfc_model : ¬ZFCModel (Fin 5) := by
  intro h
  exact infinity_fails (realize_infinity.mpr h.infinity)

theorem singleton_pair_has_exact_members :
    (isPair (bvar 0) (bvar 0) (bvar 1)).Realize
      (Empty.elim : Empty → Fin 5) (![0, 1] : Fin 2 → Fin 5) := by
  apply (realize_isPair _ _ _ _ _).mpr
  change ∀ z : Fin 5, member z 1 ↔ z = 0 ∨ z = 0
  decide

theorem kuratowski_pair_of_empty_sets : IsOrderedPair (0 : Fin 5) 0 2 := by
  refine ⟨1, 1, ?_, ?_, ?_⟩
  · change ∀ z : Fin 5, member z 1 ↔ z = 0 ∨ z = 0
    decide
  · change ∀ z : Fin 5, member z 1 ↔ z = 0 ∨ z = 0
    decide
  · change ∀ z : Fin 5, member z 2 ↔ z = 1 ∨ z = 1
    decide

theorem encoded_pair_belongs_to_its_singleton :
    (orderedPairMem (bvar 0) (bvar 0) (bvar 1)).Realize
      (Empty.elim : Empty → Fin 5) (![0, 4] : Fin 2 → Fin 5) := by
  apply (realize_orderedPairMem _ _ _ _ _).mpr
  exact ⟨2, kuratowski_pair_of_empty_sets, by change member 2 4; decide⟩

private def orderedParameterFormula : language.Formula (Fin 4) :=
  (.equal (.var (.inl 2)) (.var (.inl 0)) : language.Formula (Fin 4)) ⊓
    .equal (.var (.inl 3)) (.var (.inl 1))

theorem instantiation_retains_parameter_and_variable_order :
    (instantiateTwo orderedParameterFormula (![3, 0] : Fin 2 → Fin 4) 2 1).Realize
      (Empty.elim : Empty → Fin 5) (![0, 0, 3, 3] : Fin 4 → Fin 5) := by
  apply (realize_instantiateTwo _ _ _ _ _ _).mpr
  simp [orderedParameterFormula, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.Realize]
  decide

theorem swapping_distinguished_variables_fails :
    ¬(instantiateTwo orderedParameterFormula (![3, 0] : Fin 2 → Fin 4) 1 2).Realize
      (Empty.elim : Empty → Fin 5) (![0, 0, 3, 3] : Fin 4 → Fin 5) := by
  intro h
  have he := (realize_instantiateTwo _ _ _ _ _ _).mp h
  simp [orderedParameterFormula, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.Realize] at he
  change (0 : Fin 5) = 3 ∧ (3 : Fin 5) = 0 at he
  exact (by decide : (0 : Fin 5) ≠ 3) he.1

private def selectedMemberFormula : language.Formula (Fin 2) :=
  .equal (.var (.inl 1)) (.var (.inl 0))

theorem parameterized_separation_holds :
    (Fin 5) ⊨ separation 1 selectedMemberFormula := by
  apply (realize_separation _ _).mpr
  change ∀ params : Fin 1 → Fin 5, ∀ a : Fin 5, ∃ b : Fin 5,
    ∀ x : Fin 5, member x b ↔ member x a ∧ x = params 0
  intro params a
  exact (by decide : ∀ p a : Fin 5, ∃ b : Fin 5,
    ∀ x : Fin 5, member x b ↔ member x a ∧ x = p) (params 0) a

private def constantImageFormula : language.Formula (Fin 3) :=
  .equal (.var (.inl 2)) (.var (.inl 0))

theorem parameterized_replacement_fails :
    ¬(Fin 5) ⊨ replacement 1 constantImageFormula := by
  intro h
  have hs := (realize_replacement _ _).mp h (![3] : Fin 1 → Fin 5) 1
  have hp : ∀ x : Fin 5, Membership x 1 → ∃! y : Fin 5,
      constantImageFormula.Realize
        (Fin.lastCases y (Fin.lastCases x (![3] : Fin 1 → Fin 5))) := by
    intro x _hx
    refine ⟨3, ?_, ?_⟩
    · rfl
    · intro y hy
      change y = 3 at hy
      exact hy
  obtain ⟨b, hb⟩ := hs hp
  have hm : member 3 b := (hb 3).mpr ⟨0, by change member 0 1; decide, rfl⟩
  exact (by decide : ∀ b : Fin 5, ¬member 3 b) b hm

end FiveSets

namespace SelfLoop

local instance instSelfLoop : language.Structure PUnit := structureOfRelation (fun _ _ => True)

theorem foundation_fails : ¬PUnit ⊨ foundation := by
  intro h
  obtain ⟨y, _, hy⟩ := realize_foundation.mp h PUnit.unit ⟨PUnit.unit, trivial⟩
  exact hy PUnit.unit trivial trivial

end SelfLoop

end MaterialZFCFiniteWitnessesTests
