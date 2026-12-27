/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialLimitHomotopyLimitComparison
public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitCoefficients
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Coefficient naturality of the canonical completion comparison

An additive coefficient functor has its native limit-post map and its
constructed shifted-cone product comparison. They preserve the actual
limit-to-holim map without an exactness or product-preservation hypothesis.
Preservation of the particular tower limit and its particular tower product
earns the corresponding two isomorphisms. Restriction of scalars supplies
these hypotheses from its native limit preservation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC uD vD uR uS w

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts (CochainComplex C ℤ)]
  [HasCountableProducts (CochainComplex D ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex C ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex D ℤ)]
  (Φ : C ⥤ D) [Φ.Additive] (A : ℕᵒᵖ ⥤ CochainComplex C ℤ)

/-- The native coefficient limit-post map retains the actual product comparison. -/
@[reassoc]
theorem sequentialLimitPost_toProduct :
    limit.post A (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) ≫
        sequentialLimitToProduct (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)) =
      (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialLimitToProduct A) ≫
        piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ))
          (fun k : ℕ => A.obj (op k)) := by
  let F : CochainComplex C ℤ ⥤ CochainComplex D ℤ :=
    Φ.mapHomologicalComplex (ComplexShape.up ℤ)
  change limit.post A F ≫ sequentialLimitToProduct (A ⋙ F) =
    F.map (sequentialLimitToProduct A) ≫ piComparison F (fun k : ℕ => A.obj (op k))
  apply Pi.hom_ext
  intro k
  let X : ℕ → CochainComplex C ℤ := fun j => A.obj (op j)
  have hπ : piComparison F X ≫ Pi.π (fun j : ℕ => (A ⋙ F).obj (op j)) k =
      F.map (Pi.π X k) := by
    simpa only [Functor.comp_obj] using piComparison_comp_π F X k
  simp only [Category.assoc, sequentialLimitToProduct_π, limit.post_π]
  rw [hπ, ← F.map_comp, sequentialLimitToProduct_π A k]

private theorem sequentialHomotopyLimitCoefficientMap_f (n : ℤ) :
    (sequentialHomotopyLimitCoefficientMap Φ A).f n =
      (sequentialHomotopyLimitConeCoefficientMap Φ A).f (n - 1) := by
  let F : CochainComplex C ℤ ⥤ CochainComplex D ℤ :=
    Φ.mapHomologicalComplex (ComplexShape.up ℤ)
  let S : CochainComplex D ℤ ⥤ CochainComplex D ℤ := CochainComplex.shiftFunctor D (-1 : ℤ)
  let K : CochainComplex C ℤ := sequentialHomotopyLimitCone A
  let L : CochainComplex D ℤ := sequentialHomotopyLimitCone (A ⋙ F)
  let t : F.obj K ⟶ L := sequentialHomotopyLimitConeCoefficientMap Φ A
  let u : F.obj (sequentialHomotopyLimit A) ⟶ S.obj (F.obj K) :=
    (F.commShiftIso (-1 : ℤ)).hom.app K
  let X : D := (F.obj K).X (n - 1)
  let Y : D := L.X (n - 1)
  let uComp : X ⟶ X := u.f n
  let tComp : X ⟶ Y := (S.map t).f n
  let comp : X ⟶ Y := (u ≫ S.map t).f n
  have hu : uComp = 𝟙 X :=
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f Φ K (-1 : ℤ) n
  have ht : tComp = t.f (n - 1) :=
    CochainComplex.shiftFunctor_map_f' t (-1 : ℤ) n
  have hcomp : comp = uComp ≫ tComp := HomologicalComplex.comp_f u (S.map t) n
  have h : uComp ≫ tComp = t.f (n - 1) := by
    rw [hu, Category.id_comp, ht]
  change comp = t.f (n - 1)
  exact hcomp.trans h

private theorem sequentialHomotopyLimit_snd_v
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) :
    (mappingCone.snd (sequentialDifference T)).v (n - 1) (n - 1) (add_zero (n - 1)) =
      sequentialHomotopyLimitSecond T n := by
  let K : CochainComplex C ℤ := mappingCone (sequentialDifference T)
  let L : CochainComplex C ℤ := sequentialProduct T
  let snd (i : ℤ) : K.X i ⟶ L.X i := homotopyCofiber.sndX (sequentialDifference T) i
  change (CochainComplex.HomComplex.Cochain.ofHoms (F := K) (G := L) snd).v
    (n - 1) (n - 1) (add_zero (n - 1)) = snd (n - 1)
  exact CochainComplex.HomComplex.Cochain.ofHoms_v (F := K) (G := L) snd (n - 1)

/-- The actual shifted-cone coefficient map preserves the first native projection. -/
@[reassoc]
theorem sequentialHomotopyLimitCoefficientMap_first (n : ℤ) :
    (sequentialHomotopyLimitCoefficientMap Φ A).f n ≫
        sequentialHomotopyLimitFirst (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)) n =
      Φ.map (sequentialHomotopyLimitFirst A n) ≫
        (piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ))
          (fun k : ℕ => A.obj (op k))).f n := by
  have hn : n - 1 + 1 = n := by omega
  rw [sequentialHomotopyLimitCoefficientMap_f Φ A n]
  exact sequentialHomotopyLimitConeCoefficientMap_first Φ A (n - 1) n hn

/-- Its second native projection has the original preceding-degree product comparison. -/
@[reassoc]
theorem sequentialHomotopyLimitCoefficientMap_second (n : ℤ) :
    (sequentialHomotopyLimitCoefficientMap Φ A).f n ≫
        sequentialHomotopyLimitSecond (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)) n =
      Φ.map (sequentialHomotopyLimitSecond A n) ≫
        (piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ))
          (fun k : ℕ => A.obj (op k))).f (n - 1) := by
  let B : ℕᵒᵖ ⥤ CochainComplex D ℤ := A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)
  have h := sequentialHomotopyLimitConeCoefficientMap_second Φ A (n - 1)
  rw [sequentialHomotopyLimit_snd_v B n, sequentialHomotopyLimit_snd_v A n] at h
  rw [sequentialHomotopyLimitCoefficientMap_f Φ A n]
  exact h

/-- The two canonical coefficient comparisons commute with the actual completion map.
No invertibility of either coefficient comparison is used. -/
@[reassoc]
theorem sequentialLimitToHomotopyLimit_coefficient :
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialLimitToHomotopyLimit A) ≫
        sequentialHomotopyLimitCoefficientMap Φ A =
      limit.post A (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) ≫
        sequentialLimitToHomotopyLimit (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)) := by
  let B : ℕᵒᵖ ⥤ CochainComplex D ℤ := A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)
  apply HomologicalComplex.hom_ext
  intro n
  have hn : n - 1 + 1 = n := by omega
  apply (mappingCone.ext_to_iff (sequentialDifference B) (n - 1) n hn _ _).2
  constructor
  · change _ ≫ sequentialHomotopyLimitFirst B n = _ ≫ sequentialHomotopyLimitFirst B n
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc]
    rw [sequentialHomotopyLimitCoefficientMap_first Φ A n, sequentialLimitToHomotopyLimit_first B n,
      ← Category.assoc, ← Φ.map_comp, sequentialLimitToHomotopyLimit_first A n]
    have h := congrArg (fun g => g.f n) (sequentialLimitPost_toProduct Φ A)
    simpa only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] using h.symm
  · let F : CochainComplex C ℤ ⥤ CochainComplex D ℤ :=
      Φ.mapHomologicalComplex (ComplexShape.up ℤ)
    let f : limit A ⟶ sequentialHomotopyLimit A := sequentialLimitToHomotopyLimit A
    let g : limit B ⟶ sequentialHomotopyLimit B := sequentialLimitToHomotopyLimit B
    let c : F.obj (sequentialHomotopyLimit A) ⟶ sequentialHomotopyLimit B :=
      sequentialHomotopyLimitCoefficientMap Φ A
    let post : F.obj (limit A) ⟶ limit B := limit.post A F
    let X : D := (F.obj (limit A)).X n
    let Y : D := (sequentialHomotopyLimit B).X n
    let Z : D := (sequentialProduct B).X (n - 1)
    let p : Y ⟶ Z := sequentialHomotopyLimitSecond B n
    let pA : (sequentialHomotopyLimit A).X n ⟶ (sequentialProduct A).X (n - 1) :=
      sequentialHomotopyLimitSecond A n
    let q : (F.obj (sequentialProduct A)).X (n - 1) ⟶ Z :=
      (piComparison F (fun k : ℕ => A.obj (op k))).f (n - 1)
    let a : X ⟶ (F.obj (sequentialHomotopyLimit A)).X n := Φ.map (f.f n)
    let x : X ⟶ Y := (F.map f ≫ c).f n
    let y : X ⟶ Y := (post ≫ g).f n
    have hx : x = a ≫ c.f n := HomologicalComplex.comp_f (F.map f) c n
    have hy : y = post.f n ≫ g.f n := HomologicalComplex.comp_f post g n
    have hc : c.f n ≫ p = Φ.map pA ≫ q :=
      sequentialHomotopyLimitCoefficientMap_second Φ A n
    have hA : f.f n ≫ pA = 0 := sequentialLimitToHomotopyLimit_second A n
    have hB : g.f n ≫ p = 0 := sequentialLimitToHomotopyLimit_second B n
    have ha : a ≫ Φ.map pA = 0 := by
      change Φ.map (f.f n) ≫ Φ.map pA = 0
      rw [← Φ.map_comp, hA, Φ.map_zero]
    have hleft : (a ≫ c.f n) ≫ p = (0 : X ⟶ Z) := by
      rw [Category.assoc, hc, ← Category.assoc, ha, zero_comp]
    have hright : (post.f n ≫ g.f n) ≫ p = (0 : X ⟶ Z) := by
      rw [Category.assoc, hB, comp_zero]
    rw [sequentialHomotopyLimit_snd_v B n]
    change x ≫ p = y ≫ p
    let project (u : X ⟶ Y) : X ⟶ Z := u ≫ p
    exact ((congrArg project hx).trans hleft).trans
      ((congrArg project hy).trans hright).symm

variable [PreservesLimit A (Φ.mapHomologicalComplex (ComplexShape.up ℤ))]
  [PreservesLimit (Discrete.functor (fun k : ℕ => A.obj (op k)))
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ))]

/-- Preservation of the actual tower limit earns the native limit coefficient isomorphism. -/
def sequentialLimitCoefficientIso :
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj (limit A) ≅
      limit (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  preservesLimitIso (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) A

/-- Its forward map is the native limit-post map used by the unqualified square. -/
theorem sequentialLimitCoefficientIso_hom :
    (sequentialLimitCoefficientIso Φ A).hom =
      limit.post A (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) := by
  apply limit.hom_ext
  intro k
  simp only [sequentialLimitCoefficientIso, preservesLimitIso_hom_π, limit.post_π]

/-- The earned limit and product-preserving holim isomorphisms retain the
same actual coefficient completion square. -/
@[reassoc]
theorem sequentialLimitToHomotopyLimit_coefficient_isos :
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialLimitToHomotopyLimit A) ≫
        (sequentialHomotopyLimitCoefficientIso Φ A).hom =
      (sequentialLimitCoefficientIso Φ A).hom ≫
        sequentialLimitToHomotopyLimit (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)) := by
  rw [sequentialLimitCoefficientIso_hom, sequentialHomotopyLimitCoefficientIso_hom]
  exact sequentialLimitToHomotopyLimit_coefficient Φ A

/-- The inverse coefficient comparisons give the same actual square in reverse. -/
@[reassoc]
theorem sequentialLimitToHomotopyLimit_coefficient_inverse :
    (sequentialLimitCoefficientIso Φ A).inv ≫
        (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialLimitToHomotopyLimit A) =
      sequentialLimitToHomotopyLimit (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)) ≫
        (sequentialHomotopyLimitCoefficientIso Φ A).inv := by
  apply (cancel_epi (sequentialLimitCoefficientIso Φ A).hom).1
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← sequentialLimitToHomotopyLimit_coefficient_isos, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end CochainComplex
