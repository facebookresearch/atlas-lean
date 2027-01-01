/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import MathlibExt.Algebra.Homology.DerivedCategory.SingleHomologyShiftNormalization

/-!
# The original termwise-functor singleton charts respect shifts

For an additive functor, the native singleton comparison on cochain
complexes respects the original singleton shifts. Its retained-degree
component is the canonical coefficient identity; every other component
has zero target. This is the physical map used by the retained bounded
homotopy source chart.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- The actual termwise singleton comparisons form the native shift
square, without any comparison or coefficient identity as a premise. -/
theorem mapSingle_shift_coherence (m a b : ℤ) (hab : m + a = b) (X : C) :
    ((F.mapHomologicalComplex (.up ℤ)).commShiftIso m).inv.app
        ((CochainComplex.singleFunctor C b).obj X) ≫
      (F.mapHomologicalComplex (.up ℤ)).map
        (((CochainComplex.singleFunctors C).shiftIso m a b hab).hom.app X) ≫
      (singleMapHomologicalComplex F (.up ℤ) a).hom.app X =
      ((singleMapHomologicalComplex F (.up ℤ) b).hom.app X)⟦m⟧' ≫
        ((CochainComplex.singleFunctors D).shiftIso m a b hab).hom.app (F.obj X) := by
  ext i
  by_cases hi : i = a
  · subst i
    obtain rfl : b = a + m := by simpa only [add_comm] using hab.symm
    let Ka := (CochainComplex.singleFunctor C a).obj X
    let Kb := (CochainComplex.singleFunctor C (a + m)).obj X
    let Da := (CochainComplex.singleFunctor D a).obj (F.obj X)
    let Db := (CochainComplex.singleFunctor D (a + m)).obj (F.obj X)
    have ca : Ka.X a = X := HomologicalComplex.single_obj_X_self (.up ℤ) a X
    have cb : Kb.X (a + m) = X := HomologicalComplex.single_obj_X_self (.up ℤ) (a + m) X
    have da : Da.X a = F.obj X := HomologicalComplex.single_obj_X_self (.up ℤ) a (F.obj X)
    have db : Db.X (a + m) = F.obj X :=
      HomologicalComplex.single_obj_X_self (.up ℤ) (a + m) (F.obj X)
    have cShift : Kb.X (a + m) = Ka.X a := cb.trans ca.symm
    have dShift : Db.X (a + m) = Da.X a := db.trans da.symm
    have hA : F.obj (Ka.X a) = Da.X a := (congrArg F.obj ca).trans da.symm
    have hB : F.obj (Kb.X (a + m)) = Db.X (a + m) := (congrArg F.obj cb).trans db.symm
    let s : Kb.X (a + m) ⟶ Ka.X a :=
      (((CochainComplex.singleFunctors C).shiftIso m a (a + m) hab).hom.app X).f a
    let t : Db.X (a + m) ⟶ Da.X a :=
      (((CochainComplex.singleFunctors D).shiftIso m a (a + m) hab).hom.app (F.obj X)).f a
    let u : F.obj (Ka.X a) ⟶ Da.X a :=
      ((singleMapHomologicalComplex F (.up ℤ) a).hom.app X).f a
    let v : F.obj (Kb.X (a + m)) ⟶ Db.X (a + m) :=
      ((singleMapHomologicalComplex F (.up ℤ) (a + m)).hom.app X).f (a + m)
    have hChart (j : ℤ) (hC : ((CochainComplex.singleFunctor C j).obj X).X j = X)
        (hD : ((CochainComplex.singleFunctor D j).obj (F.obj X)).X j = F.obj X) :
        ((singleMapHomologicalComplex F (.up ℤ) j).hom.app X).f j =
          eqToHom ((congrArg F.obj hC).trans hD.symm) := by
      refine Eq.trans (singleMapHomologicalComplex_hom_app_self F (.up ℤ) j X) ?_
      change F.map (eqToHom hC) ≫ eqToHom hD.symm = _
      exact Eq.trans
        (congrArg (fun k : F.obj (((CochainComplex.singleFunctor C j).obj X).X j) ⟶ F.obj X =>
          k ≫ eqToHom hD.symm) (eqToHom_map F hC))
        (eqToHom_trans (congrArg F.obj hC) hD.symm)
    have hs : F.map s = eqToHom (congrArg F.obj cShift) := by
      change F.map (eqToHom cShift) = _
      exact eqToHom_map F cShift
    have ht : t = eqToHom dShift := rfl
    have hu : u = eqToHom hA := hChart a ca da
    have hv : v = eqToHom hB := hChart (a + m) cb db
    have hLeft : F.map s ≫ u = eqToHom ((congrArg F.obj cShift).trans hA) :=
      Eq.trans (congrArg (fun k : F.obj (Kb.X (a + m)) ⟶ F.obj (Ka.X a) => k ≫ u) hs)
        (Eq.trans (congrArg (fun k : F.obj (Ka.X a) ⟶ Da.X a =>
          eqToHom (congrArg F.obj cShift) ≫ k) hu)
          (eqToHom_trans (congrArg F.obj cShift) hA))
    have hRight : v ≫ t = eqToHom (hB.trans dShift) :=
      Eq.trans (congrArg (fun k : F.obj (Kb.X (a + m)) ⟶ Db.X (a + m) => k ≫ t) hv)
        (Eq.trans (congrArg (fun k : Db.X (a + m) ⟶ Da.X a => eqToHom hB ≫ k) ht)
          (eqToHom_trans hB dShift))
    change 𝟙 (F.obj (Kb.X (a + m))) ≫ F.map s ≫ u = v ≫ t
    exact Eq.trans (Category.id_comp _) (Eq.trans hLeft hRight.symm)
  · exact (isZero_single_obj_X (.up ℤ) a (F.obj X) i hi).eq_of_tgt _ _

/-- The physical source reader of the original termwise singleton chart
has the same coefficient before and after the actual diagonal shift. -/
theorem mapSingle_homology_reader_shift (m a b : ℤ) (hab : m + a = b) (X : C) :
    let S := (CochainComplex.singleFunctors C).postcomp
      (F.mapHomologicalComplex (.up ℤ))
    homologyMap ((S.shiftIso m a b hab).inv.app X) a ≫
      ((homologyFunctor D (.up ℤ) 0).shiftIso m a b hab).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj ((CochainComplex.singleFunctor C b).obj X)) ≫
      homologyMap ((singleMapHomologicalComplex F (.up ℤ) b).hom.app X) b ≫
      (singleObjHomologySelfIso (.up ℤ) b (F.obj X)).hom =
      homologyMap ((singleMapHomologicalComplex F (.up ℤ) a).hom.app X) a ≫
        (singleObjHomologySelfIso (.up ℤ) a (F.obj X)).hom := by
  dsimp only
  let G := F.mapHomologicalComplex (.up ℤ)
  let S := (CochainComplex.singleFunctors C).postcomp G
  let H := homologyFunctor D (.up ℤ) 0
  let Ka := (CochainComplex.singleFunctor C a).obj X
  let Kb := (CochainComplex.singleFunctor C b).obj X
  let A := G.obj Ka
  let B := G.obj Kb
  let A' := (CochainComplex.singleFunctor D a).obj (F.obj X)
  let B' := (CochainComplex.singleFunctor D b).obj (F.obj X)
  let u : B⟦m⟧ ≅ A := (S.shiftIso m a b hab).app X
  let v : B'⟦m⟧ ≅ A' := ((CochainComplex.singleFunctors D).shiftIso m a b hab).app (F.obj X)
  let p : A ⟶ A' := (singleMapHomologicalComplex F (.up ℤ) a).hom.app X
  let q : B ⟶ B' := (singleMapHomologicalComplex F (.up ℤ) b).hom.app X
  let z : B⟦m⟧ ⟶ B'⟦m⟧ := q⟦m⟧'
  let σ : Kb⟦m⟧ ⟶ Ka := ((CochainComplex.singleFunctors C).shiftIso m a b hab).hom.app X
  let κ : B⟦m⟧ ⟶ G.obj (Kb⟦m⟧) := (G.commShiftIso m).inv.app Kb
  have hu : u.hom = κ ≫ G.map σ := by
    change (S.shiftIso m a b hab).hom.app X = κ ≫ G.map σ
    simp only [S, SingleFunctors.postcomp_shiftIso_hom_app]
    rfl
  have h : u.hom ≫ p = z ≫ v.hom :=
    Eq.trans (congrArg (fun k : B⟦m⟧ ⟶ A => k ≫ p) hu)
      (Eq.trans (Category.assoc κ (G.map σ) p) (F.mapSingle_shift_coherence m a b hab X))
  have hi : u.inv ≫ z = p ≫ v.inv := by
    have hRight : u.hom ≫ p ≫ v.inv = z :=
      Eq.trans (Category.assoc u.hom p v.inv).symm
        (Eq.trans (congrArg (fun k : B⟦m⟧ ⟶ A' => k ≫ v.inv) h)
          (Eq.trans (Category.assoc z v.hom v.inv)
            (Eq.trans (congrArg (fun k : B'⟦m⟧ ⟶ B'⟦m⟧ => z ≫ k) v.hom_inv_id)
              (Category.comp_id z))))
    exact (cancel_epi u.hom).1 (Eq.trans (u.hom_inv_id_assoc z) hRight.symm)
  let e : (B⟦m⟧).homology a ≅ B.homology b := (H.shiftIso m a b hab).app B
  let e' : (B'⟦m⟧).homology a ≅ B'.homology b := (H.shiftIso m a b hab).app B'
  let ua := homologyMap u.inv a
  let va := homologyMap v.inv a
  let pa := homologyMap p a
  let qb := homologyMap q b
  let za := homologyMap z a
  let readA : A'.homology a ⟶ F.obj X := (singleObjHomologySelfIso (.up ℤ) a (F.obj X)).hom
  let readB : B'.homology b ⟶ F.obj X := (singleObjHomologySelfIso (.up ℤ) b (F.obj X)).hom
  have hShift : e.hom ≫ qb = za ≫ e'.hom :=
    (H.shiftIso_hom_naturality m a b hab q).symm
  have hMap : ua ≫ za = pa ≫ va :=
    Eq.trans (homologyMap_comp (φ := u.inv) (ψ := z) (i := a)).symm
      (Eq.trans (congrArg (fun k : A ⟶ B'⟦m⟧ => homologyMap k a) hi)
        (homologyMap_comp (φ := p) (ψ := v.inv) (i := a)))
  have hRead : va ≫ e'.hom ≫ readB = readA :=
    CochainComplex.singleHomologyShift_normalization m a b hab (F.obj X)
  have hFirst : e.hom ≫ qb ≫ readB = za ≫ e'.hom ≫ readB :=
    Eq.trans (Category.assoc e.hom qb readB).symm
      (Eq.trans (congrArg (fun k : (B⟦m⟧).homology a ⟶ B'.homology b => k ≫ readB) hShift)
        (Category.assoc za e'.hom readB))
  have hLast : ua ≫ za ≫ e'.hom ≫ readB = pa ≫ readA :=
    Eq.trans (Category.assoc ua za (e'.hom ≫ readB)).symm
      (Eq.trans (congrArg (fun k : A.homology a ⟶ (B'⟦m⟧).homology a =>
        k ≫ e'.hom ≫ readB) hMap)
        (Eq.trans (Category.assoc pa va (e'.hom ≫ readB))
          (congrArg (fun k : A'.homology a ⟶ F.obj X => pa ≫ k) hRead)))
  change ua ≫ e.hom ≫ qb ≫ readB = pa ≫ readA
  exact Eq.trans (congrArg (fun k : (B⟦m⟧).homology a ⟶ F.obj X => ua ≫ k) hFirst) hLast

end CategoryTheory.Functor
