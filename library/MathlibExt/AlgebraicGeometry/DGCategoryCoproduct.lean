/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGMoritaCospanModels

/-!
# The disjoint union of two DG categories

Within each summand the Hom complexes and composition are unchanged. Between the
summands the Hom complex is zero, and every composition involving a change of summand
is the zero chain map. Thus the two inclusions act by identity maps on Hom complexes.

This is the coproduct model used in Brav–Dyckerhoff, *Relative Calabi–Yau structures*, §6.2, p. 29.
-/

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

open CategoryTheory Limits MonoidalCategory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGMoritaCospanModels

universe u

set_option maxHeartbeats 800000 in
-- Associativity checks the tensor-composition equation for all sixteen choices of summands.
/-- The source coproduct has its exact object set, fully faithful inclusions and zero cross Hom. -/
@[expose] public noncomputable def dg_category_coproduct (k : Type u) [Field k] (A B : DGCat k) :
    DGCoproductModel A B := by
  let H : A ⊕ B → A ⊕ B → Cochains k := fun
    | .inl a, .inl a' => dgHomComplex k a a'
    | .inr b, .inr b' => dgHomComplex k b b'
    | _, _ => HomologicalComplex.zero
  let unit : (x : A ⊕ B) → 𝟙_ (Cochains k) ⟶ H x x := fun
    | .inl a => eId (Cochains k) a
    | .inr b => eId (Cochains k) b
  let mul : (x y z : A ⊕ B) → H x y ⊗ H y z ⟶ H x z := fun
    | .inl a, .inl a', .inl a'' => eComp (Cochains k) a a' a''
    | .inr b, .inr b', .inr b'' => eComp (Cochains k) b b' b''
    | _, _, _ => 0
  have left_zero (X Y Z : Cochains k) : X ◁ (0 : Y ⟶ Z) = 0 :=
    HomologicalComplex.tensorHom_zero (𝟙 X)
  have right_zero (X Y Z : Cochains k) : (0 : X ⟶ Y) ▷ Z = 0 :=
    HomologicalComplex.zero_tensorHom (𝟙 Z)
  letI : DGCategory k (A ⊕ B) :=
    { Hom := H
      id := unit
      comp := mul
      id_comp := by
        rintro (x | x) (y | y) <;>
          first
          | exact e_id_comp (Cochains k) x y
          | exact HomologicalComplex.isZero_zero.eq_of_tgt _ _
      comp_id := by
        rintro (x | x) (y | y) <;>
          first
          | exact e_comp_id (Cochains k) x y
          | exact HomologicalComplex.isZero_zero.eq_of_tgt _ _
      assoc := by
        rintro (w | w) (x | x) (y | y) (z | z) <;> dsimp only [mul, H] <;>
          first
          | exact e_assoc (Cochains k) w x y z
          | simp only [left_zero, right_zero, comp_zero, zero_comp] }
  let L : EnrichedFunctor (Cochains k) A (A ⊕ B) :=
    { obj := Sum.inl
      map := fun _ _ => 𝟙 _
      map_id := (EnrichedFunctor.id (Cochains k) A).map_id
      map_comp := (EnrichedFunctor.id (Cochains k) A).map_comp }
  let R : EnrichedFunctor (Cochains k) B (A ⊕ B) :=
    { obj := Sum.inr
      map := fun _ _ => 𝟙 _
      map_id := (EnrichedFunctor.id (Cochains k) B).map_id
      map_comp := (EnrichedFunctor.id (Cochains k) B).map_comp }
  exact
    { category := DGCat.of k (A ⊕ B)
      objects := Equiv.refl _
      inl := L
      inr := R
      inl_object := fun _ => rfl
      inr_object := fun _ => rfl
      inl_fullyFaithful := fun a a' => inferInstanceAs (IsIso (𝟙 (dgHomComplex k a a')))
      inr_fullyFaithful := fun b b' => inferInstanceAs (IsIso (𝟙 (dgHomComplex k b b')))
      cross_zero := fun _ _ => ⟨HomologicalComplex.isZero_zero, HomologicalComplex.isZero_zero⟩ }

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
