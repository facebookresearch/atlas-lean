/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Shifted homology and cycle coordinates

The homology of a shifted cochain complex uses the corresponding degree in the
original complex. The comparison retains shifted homology maps and the
coordinate equations for cycle lifts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex₂.PartialTotalSecondPageInternal

/-- An inverse isomorphism followed by its forward map cancels at the end of a composite. -/
theorem partialTotalIsoInvHomEnd
    {D : Type*} [Category D] {A B X : D} (a : A ⟶ B) (e : X ≅ B) :
    (a ≫ e.inv) ≫ e.hom = a := by
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The shifted degree-zero homology functor has the corresponding degree homology object. -/
theorem partialTotalHomologyFunctorShiftObj
    {D : Type*} [Category D] [Abelian D] (K : CochainComplex D ℤ) (i : ℤ) :
    ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) 0).shift i).obj K =
      K.homology i :=
  rfl

/--
Homology of a shifted cochain complex in degree `i` uses degree `n + i` in the original complex.
-/
def partialTotalShiftHomologyIso
    {D : Type*} [Category D] [Abelian D]
    (K : CochainComplex D ℤ) (n i i' : ℤ) (hi' : n + i = i') :
    (K⟦n⟧).homology i ≅ K.homology i' :=
  (eqToIso (partialTotalHomologyFunctorShiftObj (K⟦n⟧) i)).symm ≪≫
    ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) 0).shiftIso
      n i i' hi').app K ≪≫
    eqToIso (partialTotalHomologyFunctorShiftObj K i')

/-- Source and target isomorphism coordinates transport the given inverse-map equality. -/
theorem partialTotalIsoTransportEq
    {D : Type*} [Category D] {A B₀ C₀ B₁ C₁ : D}
    (s : B₀ ≅ C₀) (eS : B₀ ≅ B₁) (eT : C₀ ≅ C₁)
    {f : A ⟶ B₀} {g : A ⟶ C₀} (h : f = g ≫ s.inv) :
    f ≫ eS.hom = (g ≫ eT.hom) ≫ (eS.symm ≪≫ s ≪≫ eT).inv := by
  calc
    f ≫ eS.hom = (g ≫ s.inv) ≫ eS.hom :=
      congrArg (fun k : A ⟶ B₀ => k ≫ eS.hom) h
    _ = (g ≫ eT.hom) ≫ (eS.symm ≪≫ s ≪≫ eT).inv := by
      simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc]

/-- A shifted homology map factors through the cochain-shift homology coordinate. -/
theorem partialTotalShiftMapHomology
    {D : Type*} [Category D] [Abelian D]
    {K L : CochainComplex D ℤ} {n : ℤ} (z : K ⟶ L⟦n⟧)
    (i i' : ℤ) (hi' : n + i = i') :
    (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) 0).shiftMap z i i' hi' =
      HomologicalComplex.homologyMap z i ≫
        (partialTotalShiftHomologyIso L n i i' hi').hom := by
  let s : (L⟦n⟧).homology i ≅ L.homology i' :=
    ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) 0).shiftIso
      n i i' hi').app L
  change HomologicalComplex.homologyMap z i ≫ s.hom =
    HomologicalComplex.homologyMap z i ≫
      (𝟙 ((L⟦n⟧).homology i) ≫ s.hom ≫ 𝟙 (L.homology i'))
  rw [Category.id_comp, Category.comp_id]

/-- Cycle lifts commute with the cochain-shift homology coordinate. -/
theorem partialTotalLiftCyclesShiftHomology
    {D : Type*} [Category D] [Abelian D]
    (K : CochainComplex D ℤ) {A : D} {n i : ℤ} (f : A ⟶ (K⟦n⟧).X i)
    (j : ℤ) (hj : (ComplexShape.up ℤ).next i = j)
    (hf : f ≫ (K⟦n⟧).d i j = 0) (i' : ℤ) (hi' : n + i = i')
    (j' : ℤ) (hj' : (ComplexShape.up ℤ).next i' = j') :
    ∃ hy : (f ≫ (K.shiftFunctorObjXIso n i i' (by omega)).hom) ≫ K.d i' j' = 0,
      (K⟦n⟧).liftCycles f j hj hf ≫ (K⟦n⟧).homologyπ i ≫
          (partialTotalShiftHomologyIso K n i i' hi').hom =
        K.liftCycles (f ≫ (K.shiftFunctorObjXIso n i i' (by omega)).hom) j' hj' hy ≫
          K.homologyπ i' := by
  have hy : (f ≫ (K.shiftFunctorObjXIso n i i' (by omega)).hom) ≫ K.d i' j' = 0 := by
    simp only [CochainComplex.next] at hj hj'
    obtain rfl : i' = i + n := by omega
    obtain rfl : j' = j + n := by omega
    dsimp at hf ⊢
    simp only [Linear.comp_units_smul] at hf
    apply (one_smul (M := ℤˣ) _).symm.trans _
    rw [← Int.units_mul_self n.negOnePow, mul_smul, Category.comp_id, hf, smul_zero]
  let s : (K⟦n⟧).homology i ≅ K.homology i' :=
    ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) 0).shiftIso
      n i i' hi').app K
  let eS : (K⟦n⟧).homology i ≅ (K⟦n⟧).homology i :=
    eqToIso (partialTotalHomologyFunctorShiftObj (K⟦n⟧) i)
  let eT : K.homology i' ≅ K.homology i' :=
    eqToIso (partialTotalHomologyFunctorShiftObj K i')
  let E := partialTotalShiftHomologyIso K n i i' hi'
  let f₀ : A ⟶ (K⟦n⟧).homology i :=
    (K⟦n⟧).liftCycles f j hj hf ≫ (K⟦n⟧).homologyπ i ≫ eS.inv
  let g₀ : A ⟶ K.homology i' :=
    K.liftCycles (f ≫ (K.shiftFunctorObjXIso n i i' (by omega)).hom) j' hj' hy ≫
      K.homologyπ i' ≫ eT.inv
  have hnative : f₀ = g₀ ≫ s.inv := by
    change (K⟦n⟧).liftCycles f j hj hf ≫
        (K⟦n⟧).homologyπ i ≫ 𝟙 ((K⟦n⟧).homology i) =
      (K.liftCycles (f ≫ (K.shiftFunctorObjXIso n i i' (by omega)).hom)
          j' hj' hy ≫ K.homologyπ i' ≫ 𝟙 (K.homology i')) ≫ s.inv
    rw [Category.comp_id, Category.comp_id, Category.assoc]
    exact CochainComplex.liftCycles_shift_homologyπ K f j hj hf i' hi' j' hj'
  have htransport := partialTotalIsoTransportEq s eS eT hnative
  change f₀ ≫ eS.hom = (g₀ ≫ eT.hom) ≫ E.inv at htransport
  have hS :
      f₀ ≫ eS.hom = (K⟦n⟧).liftCycles f j hj hf ≫ (K⟦n⟧).homologyπ i := by
    simpa only [f₀, Category.assoc] using
      partialTotalIsoInvHomEnd
        ((K⟦n⟧).liftCycles f j hj hf ≫ (K⟦n⟧).homologyπ i) eS
  have hT :
      g₀ ≫ eT.hom =
        K.liftCycles (f ≫ (K.shiftFunctorObjXIso n i i' (by omega)).hom) j' hj' hy ≫
          K.homologyπ i' := by
    simpa only [g₀, Category.assoc] using
      partialTotalIsoInvHomEnd
        (K.liftCycles (f ≫ (K.shiftFunctorObjXIso n i i' (by omega)).hom) j' hj' hy ≫
          K.homologyπ i') eT
  have hnormalized :
      (K⟦n⟧).liftCycles f j hj hf ≫ (K⟦n⟧).homologyπ i =
        (K.liftCycles (f ≫ (K.shiftFunctorObjXIso n i i' (by omega)).hom) j' hj' hy ≫
          K.homologyπ i') ≫ E.inv :=
    hS.symm.trans (htransport.trans
      (congrArg (fun t : A ⟶ K.homology i' => t ≫ E.inv) hT))
  have hfinal :
      ((K⟦n⟧).liftCycles f j hj hf ≫ (K⟦n⟧).homologyπ i) ≫ E.hom =
        K.liftCycles (f ≫ (K.shiftFunctorObjXIso n i i' (by omega)).hom) j' hj' hy ≫
          K.homologyπ i' :=
    (congrArg (fun t : A ⟶ (K⟦n⟧).homology i => t ≫ E.hom) hnormalized).trans
      (partialTotalIsoInvHomEnd
        (K.liftCycles (f ≫ (K.shiftFunctorObjXIso n i i' (by omega)).hom) j' hj' hy ≫
          K.homologyπ i') E)
  refine ⟨hy, ?_⟩
  simpa only [E, Category.assoc] using hfinal

end HomologicalComplex₂.PartialTotalSecondPageInternal
