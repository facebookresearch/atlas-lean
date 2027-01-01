/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The square for the second projection is the dual-factor calculation of
`Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean`, `of_prod_fst_with_id`.
Copyright (c) 2022 Kim Morrison. All rights reserved.
Released under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Kim Morrison, Joël Riou, Calle Sönne
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-!
# Products of open charts over a scheme

The product of two open chart maps in the slice is again an open chart. A point of the product
lifts when both its projections lift.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace ProductOpenPatch
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

private lemma sndSquare {D : Type*} [Category D] [HasBinaryProducts D] {A T : D} (U : D) (j : A
    ⟶ T) :
    IsPullback prod.snd (prod.map (𝟙 U) j) j prod.snd := by
  apply IsPullback.mk' (prod.map_snd _ _).symm
  · intro W f g hs hm
    apply prod.hom_ext _ hs
    simpa only [Category.assoc, prod.map_fst, Category.comp_id] using hm =≫ prod.fst
  · intro W a b h
    refine ⟨prod.lift (b ≫ prod.fst) a, prod.lift_snd .., prod.hom_ext ?_ ?_⟩
    · simp
    · simpa using h

variable {X : Scheme.{u}} {A B T W : Over X} (i : B ⟶ A) (j : W ⟶ T)
/-- Change the second factor while holding the first fixed. -/
abbrev m := prod.map (𝟙 B) j
/-- Change the first factor while holding the second fixed. -/
abbrev k := prod.map i (𝟙 T)
private lemma factor : prod.map i j = m (B := B) j ≫ k (T := T) i := by
  apply prod.hom_ext <;> simp [k, m]

/-- Products of open immersions in the slice are open immersions of schemes. -/
lemma isOpen [IsOpenImmersion i.left] [IsOpenImmersion j.left] : IsOpenImmersion
    (prod.map i j).left := by
  have hk := (IsPullback.of_prod_fst_with_id i T).map (Over.forget X)
  have hm := (sndSquare B j).map (Over.forget X)
  have hi : IsOpenImmersion (k (T := T) i).left := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) hk ‹_›
  have hj : IsOpenImmersion (m (B := B) j).left := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) hm ‹_›
  rw [factor]
  exact MorphismProperty.comp_mem (@IsOpenImmersion) _ _ hj hi

/-- A product point lifts if both its projections lift to their respective charts. -/
lemma preimage (z : (A ⨯ T).left) (a : B.left) (t : W.left)
    (ha : i.left a = (prod.fst (X := A) (Y := T)).left z)
    (ht : j.left t = (prod.snd (X := A) (Y := T)).left z) : ∃ p, (prod.map i j).left p = z := by
  have hk := (IsPullback.of_prod_fst_with_id i T).map (Over.forget X)
  have hm := (sndSquare B j).map (Over.forget X)
  obtain ⟨z', _, hz'⟩ := Scheme.exists_preimage_of_isPullback hk a z ha
  change (k (T := T) i).left z' = z at hz'
  have h : (prod.snd (X := B) (Y := T)).left z' = (prod.snd (X := A) (Y := T)).left z := by
    rw [← hz', ← Scheme.Hom.comp_apply]
    have hc : k (T := T) i ≫ prod.snd = prod.snd := (prod.map_snd ..).trans (Category.comp_id _)
    exact congrArg (fun q : B ⨯ T ⟶ T ↦ q.left z') hc.symm
  obtain ⟨w, _, hw⟩ := Scheme.exists_preimage_of_isPullback hm t z' (ht.trans h.symm)
  refine ⟨w, ?_⟩
  rw [factor]
  exact (congrArg (k (T := T) i).left hw).trans hz'

end ProductOpenPatch
end AlgebraicGeometry.RootStackArtin
