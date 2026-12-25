/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Normalization of singleton homology under the actual shifts

The canonical homology reader of a singleton is compatible with its
native singleton-shift isomorphism and cohomology shift isomorphism.
The proof retains the original cycle and homology projections. In the
retained degree, the shifted singleton component is the canonical
identity of the coefficient object.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem singleShiftInverse_component (m a b : ℤ) (hab : m + a = b) (X : C) :
    let K := (singleFunctor C b).obj X
    let s := ((singleFunctors C).shiftIso m a b hab).inv.app X
    (singleObjXSelf (.up ℤ) a X).inv ≫ s.f a ≫
        (K.shiftFunctorObjXIso m a b (by simpa only [add_comm] using hab.symm)).hom =
      (singleObjXSelf (.up ℤ) b X).inv := by
  dsimp only
  obtain rfl : b = a + m := by simpa only [add_comm] using hab.symm
  let Ka := (singleFunctor C a).obj X
  let Kb := (singleFunctor C (a + m)).obj X
  have hKa : Ka.X a = X := HomologicalComplex.single_obj_X_self (.up ℤ) a X
  have hKb : Kb.X (a + m) = X := HomologicalComplex.single_obj_X_self (.up ℤ) (a + m) X
  have hX : (Kb⟦m⟧).X a = Kb.X (a + m) := shiftFunctor_obj_X' Kb m a
  have hLift : Ka.X a = (Kb⟦m⟧).X a := hKa.trans (hKb.symm.trans hX.symm)
  change eqToHom hKa.symm ≫ eqToHom hLift ≫ eqToHom hX = eqToHom hKb.symm
  exact Eq.trans
    (congrArg (fun k : Ka.X a ⟶ Kb.X (a + m) => eqToHom hKa.symm ≫ k)
      (eqToHom_trans hLift hX))
    (eqToHom_trans hKa.symm (hLift.trans hX))

/-- The original coefficient-to-homology map is unchanged by the native
singleton shift and the actual cohomology shift comparison. -/
@[reassoc]
theorem singleHomologyInverse_shift (m a b : ℤ) (hab : m + a = b) (X : C) :
    (singleObjHomologySelfIso (.up ℤ) a X).inv ≫
      homologyMap (((singleFunctors C).shiftIso m a b hab).inv.app X) a ≫
      ((homologyFunctor C (.up ℤ) 0).shiftIso m a b hab).hom.app
        ((singleFunctor C b).obj X) =
      (singleObjHomologySelfIso (.up ℤ) b X).inv := by
  let Ka := (singleFunctor C a).obj X
  let Kb := (singleFunctor C b).obj X
  let s : Ka ⟶ Kb⟦m⟧ := ((singleFunctors C).shiftIso m a b hab).inv.app X
  let f : X ⟶ (Kb⟦m⟧).X a := (singleObjXSelf (.up ℤ) a X).inv ≫ s.f a
  have hf : f ≫ (Kb⟦m⟧).d a (a + 1) = 0 := by
    simp [Kb, shiftFunctor_obj_d']
  have ha : (ComplexShape.up ℤ).next a = a + 1 :=
    (ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel a (a + 1) from rfl)
  have hb : (ComplexShape.up ℤ).next b = b + 1 :=
    (ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel b (b + 1) from rfl)
  have hca : Ka.liftCycles (singleObjXSelf (.up ℤ) a X).inv (a + 1) ha
      (by simp [Ka]) = (singleObjCyclesSelfIso (.up ℤ) a X).inv := by
    apply (cancel_mono (Ka.iCycles a)).1
    rw [liftCycles_i]
    exact (singleObjCyclesSelfIso_inv_iCycles (.up ℤ) a X).symm
  have hcb : Kb.liftCycles (singleObjXSelf (.up ℤ) b X).inv (b + 1) hb
      (by simp [Kb]) = (singleObjCyclesSelfIso (.up ℤ) b X).inv := by
    apply (cancel_mono (Kb.iCycles b)).1
    rw [liftCycles_i]
    exact (singleObjCyclesSelfIso_inv_iCycles (.up ℤ) b X).symm
  have hc : (singleObjCyclesSelfIso (.up ℤ) a X).inv ≫ cyclesMap s a =
      (Kb⟦m⟧).liftCycles f (a + 1) ha hf := by
    simpa only [hca, f] using
      (liftCycles_comp_cyclesMap (K := Ka) (L := Kb⟦m⟧) (i := a)
        (singleObjXSelf (.up ℤ) a X).inv (a + 1) ha (by simp [Ka]) s)
  have hcomp : f ≫
      (Kb.shiftFunctorObjXIso m a b (by simpa only [add_comm] using hab.symm)).hom =
        (singleObjXSelf (.up ℤ) b X).inv := by
    simpa only [f, Category.assoc] using singleShiftInverse_component m a b hab X
  have hs := liftCycles_shift_homologyπ Kb (n := m) (i := a)
    f (a + 1) ha hf b hab (b + 1) hb
  have hs' : (Kb⟦m⟧).liftCycles f (a + 1) ha hf ≫ (Kb⟦m⟧).homologyπ a =
      (singleObjCyclesSelfIso (.up ℤ) b X).inv ≫ Kb.homologyπ b ≫
        ((homologyFunctor C (.up ℤ) 0).shiftIso m a b hab).inv.app Kb := by
    simpa only [hcomp, hcb] using hs
  let Ks := Kb⟦m⟧
  let e : Ks.homology a ≅ Kb.homology b :=
    ((homologyFunctor C (.up ℤ) 0).shiftIso m a b hab).app Kb
  let ea : Ka.homology a ≅ X := singleObjHomologySelfIso (.up ℤ) a X
  let eb : Kb.homology b ≅ X := singleObjHomologySelfIso (.up ℤ) b X
  let ca : X ⟶ Ka.cycles a := (singleObjCyclesSelfIso (.up ℤ) a X).inv
  let cb : X ⟶ Kb.cycles b := (singleObjCyclesSelfIso (.up ℤ) b X).inv
  let la : X ⟶ Ks.cycles a := Ks.liftCycles f (a + 1) ha hf
  let g : Ka.homology a ⟶ Ks.homology a := homologyMap s a
  have hA : ca ≫ Ka.homologyπ a = ea.inv := singleObjCyclesSelfIso_inv_homologyπ (.up ℤ) a X
  have hB : cb ≫ Kb.homologyπ b = eb.inv := singleObjCyclesSelfIso_inv_homologyπ (.up ℤ) b X
  have hπ : Ka.homologyπ a ≫ g = cyclesMap s a ≫ Ks.homologyπ a :=
    homologyπ_naturality (φ := s) (i := a)
  have hLeft : ea.inv ≫ g = la ≫ Ks.homologyπ a :=
    Eq.trans (congrArg (fun k : X ⟶ Ka.homology a => k ≫ g) hA.symm)
      (Eq.trans (Category.assoc ca (Ka.homologyπ a) g)
        (Eq.trans (congrArg (fun k : Ka.cycles a ⟶ Ks.homology a => ca ≫ k) hπ)
          (Eq.trans (Category.assoc ca (cyclesMap s a) (Ks.homologyπ a)).symm
            (congrArg (fun k : X ⟶ Ks.cycles a => k ≫ Ks.homologyπ a) hc))))
  have hNativeShift : la ≫ Ks.homologyπ a = cb ≫ Kb.homologyπ b ≫ e.inv := hs'
  have hRight : la ≫ Ks.homologyπ a = eb.inv ≫ e.inv :=
    Eq.trans hNativeShift
      (Eq.trans (Category.assoc cb (Kb.homologyπ b) e.inv).symm
        (congrArg (fun k : X ⟶ Kb.homology b => k ≫ e.inv) hB))
  have hCancel : (eb.inv ≫ e.inv) ≫ e.hom = eb.inv :=
    Eq.trans (Category.assoc eb.inv e.inv e.hom)
      (Eq.trans (congrArg (fun k : Kb.homology b ⟶ Kb.homology b => eb.inv ≫ k)
        e.inv_hom_id) (Category.comp_id eb.inv))
  change ea.inv ≫ g ≫ e.hom = eb.inv
  exact Eq.trans (Category.assoc ea.inv g e.hom).symm
    (Eq.trans (congrArg (fun k : X ⟶ Ks.homology a => k ≫ e.hom)
      (Eq.trans hLeft hRight)) hCancel)

/-- The canonical singleton homology reader normalizes the actual shifted
cohomology map, in the forward coefficient direction as well. -/
@[reassoc]
theorem singleHomologyShift_normalization (m a b : ℤ) (hab : m + a = b) (X : C) :
    homologyMap (((singleFunctors C).shiftIso m a b hab).inv.app X) a ≫
      ((homologyFunctor C (.up ℤ) 0).shiftIso m a b hab).hom.app
        ((singleFunctor C b).obj X) ≫
      (singleObjHomologySelfIso (.up ℤ) b X).hom =
      (singleObjHomologySelfIso (.up ℤ) a X).hom := by
  let Ka := (singleFunctor C a).obj X
  let Kb := (singleFunctor C b).obj X
  let Ks := Kb⟦m⟧
  let s : Ka ⟶ Ks := ((singleFunctors C).shiftIso m a b hab).inv.app X
  let g : Ka.homology a ⟶ Ks.homology a := homologyMap s a
  let e : Ks.homology a ≅ Kb.homology b :=
    ((homologyFunctor C (.up ℤ) 0).shiftIso m a b hab).app Kb
  let ea : Ka.homology a ≅ X := singleObjHomologySelfIso (.up ℤ) a X
  let eb : Kb.homology b ≅ X := singleObjHomologySelfIso (.up ℤ) b X
  change g ≫ e.hom ≫ eb.hom = ea.hom
  have hInv : ea.inv ≫ g ≫ e.hom = eb.inv := singleHomologyInverse_shift m a b hab X
  have hAssoc : ea.inv ≫ g ≫ e.hom ≫ eb.hom = (ea.inv ≫ g ≫ e.hom) ≫ eb.hom :=
    Eq.trans (congrArg (fun k : Ka.homology a ⟶ X => ea.inv ≫ k)
      (Category.assoc g e.hom eb.hom).symm)
      (Category.assoc ea.inv (g ≫ e.hom) eb.hom).symm
  apply (cancel_epi ea.inv).1
  exact Eq.trans hAssoc
    (Eq.trans (congrArg (fun k : X ⟶ Kb.homology b => k ≫ eb.hom) hInv)
      (Eq.trans eb.inv_hom_id ea.inv_hom_id.symm))

end CochainComplex
