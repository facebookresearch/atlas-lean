/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus

/-!
# The original exact-functor singleton and homotopy-localization square

The native singleton comparison is defined using the cochain quotient `Q`.
The original derived unit uses the homotopy quotient `Qh`. Their actual
factorization maps agree on a singleton. This equation uses the original
mapped-singleton chain isomorphism and the native quotient comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC wC uD vD wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem singleQhInverseComponent (n : ℤ) (X : C) :
    (DerivedCategory.singleFunctorIsoCompQh C n).inv.app X =
      (DerivedCategory.quotientCompQhIso C).hom.app
        ((CochainComplex.singleFunctor C n).obj X) := by
  let S := CochainComplex.singleFunctor C n
  let Q := HomotopyCategory.quotient C (.up ℤ)
  let Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C := DerivedCategory.Qh
  let K := S.obj X
  let A := Qh.obj (Q.obj K)
  let B := DerivedCategory.Q.obj K
  let p : A ⟶ A := (Functor.associator S Q Qh).hom.app X
  let q : A ⟶ B :=
    (Functor.isoWhiskerLeft S (DerivedCategory.quotientCompQhIso C)).hom.app X
  let u : A ⟶ B := (DerivedCategory.quotientCompQhIso C).hom.app K
  change p ≫ q = u
  have hp : p = 𝟙 A := rfl
  have hq : q = u := rfl
  exact Eq.trans (congrArg (fun k : A ⟶ A => k ≫ q) hp)
    (Eq.trans (Category.id_comp q) hq)

/-- The native exact derived singleton comparison agrees with the same
homotopy-localization chart and the actual mapped-singleton chain map. -/
theorem mapDerivedCategorySingleFunctor_qh_square (n : ℤ) (X : C) :
    F.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQh C n).inv.app X) ≫
      (F.mapDerivedCategorySingleFunctor n).hom.app X =
      F.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.singleFunctor C n).obj X) ≫
      DerivedCategory.Qh.map
        ((F.mapHomotopyCategoryFactors (.up ℤ)).hom.app
            ((CochainComplex.singleFunctor C n).obj X) ≫
          (HomotopyCategory.quotient D (.up ℤ)).map
            ((singleMapHomologicalComplex F (.up ℤ) n).hom.app X)) ≫
      (DerivedCategory.singleFunctorIsoCompQh D n).inv.app (F.obj X) := by
  let K := (CochainComplex.singleFunctor C n).obj X
  let L := (F.mapHomologicalComplex (.up ℤ)).obj K
  let M := (CochainComplex.singleFunctor D n).obj (F.obj X)
  let P := F.mapDerivedCategory
  let G := F.mapHomotopyCategory (.up ℤ)
  let Qc : CochainComplex C ℤ ⥤ DerivedCategory C := DerivedCategory.Q
  let Qd : CochainComplex D ℤ ⥤ DerivedCategory D := DerivedCategory.Q
  let Hc := HomotopyCategory.quotient C (.up ℤ)
  let Hd := HomotopyCategory.quotient D (.up ℤ)
  let Qhc : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C := DerivedCategory.Qh
  let Qhd : HomotopyCategory D (.up ℤ) ⥤ DerivedCategory D := DerivedCategory.Qh
  let A := P.obj (Qhc.obj (Hc.obj K))
  let B := P.obj (Qc.obj K)
  let V := Qd.obj L
  let W := Qd.obj M
  let U₀ := Qhd.obj (G.obj (Hc.obj K))
  let U₁ := Qhd.obj (Hd.obj L)
  let U₂ := Qhd.obj (Hd.obj M)
  let g : L ⟶ M := (singleMapHomologicalComplex F (.up ℤ) n).hom.app X
  let c : Qhc.obj (Hc.obj K) ⟶ Qc.obj K := (DerivedCategory.quotientCompQhIso C).hom.app K
  let x : A ⟶ B := P.map c
  let y : B ⟶ V := F.mapDerivedCategoryFactors.hom.app K
  let z : V ⟶ W := Qd.map g
  let a : B ⟶ W := (F.mapDerivedCategorySingleFunctor n).hom.app X
  let b : A ⟶ U₀ := F.mapDerivedCategoryFactorsh.hom.app (Hc.obj K)
  let d : U₁ ≅ V := (DerivedCategory.quotientCompQhIso D).app L
  let e : U₂ ≅ W := (DerivedCategory.quotientCompQhIso D).app M
  let p : G.obj (Hc.obj K) ≅ Hd.obj L := (F.mapHomotopyCategoryFactors (.up ℤ)).app K
  let t : Hd.obj L ⟶ Hd.obj M := Hd.map g
  let v : U₀ ⟶ U₂ := Qhd.map (p.hom ≫ t)
  let l : Qhc.obj (Hc.obj K) ⟶ Qc.obj K :=
    (DerivedCategory.singleFunctorIsoCompQh C n).inv.app X
  let r : U₂ ⟶ W := (DerivedCategory.singleFunctorIsoCompQh D n).inv.app (F.obj X)
  have hl : P.map l = x :=
    congrArg (fun k : Qhc.obj (Hc.obj K) ⟶ Qc.obj K => P.map k)
      (singleQhInverseComponent n X)
  have hr : r = e.hom := singleQhInverseComponent n (F.obj X)
  have ha : a = y ≫ z := by
    change P.map (𝟙 (Qc.obj K)) ≫ 𝟙 B ≫ y ≫ 𝟙 V ≫ z ≫ 𝟙 W ≫ 𝟙 W = y ≫ z
    refine Eq.trans (congrArg (fun k : B ⟶ B => k ≫ 𝟙 B ≫ y ≫ 𝟙 V ≫ z ≫ 𝟙 W ≫ 𝟙 W)
      (P.map_id (Qc.obj K))) ?_
    simp only [Category.id_comp, Category.comp_id]
    exact Category.id_comp (y ≫ z : B ⟶ W)
  have hb : b = x ≫ y ≫ d.inv ≫ Qhd.map p.inv :=
    F.mapDerivedCategoryFactorsh_hom_app K
  have hNat : Qhd.map t ≫ e.hom = d.hom ≫ z :=
    DerivedCategory.quotientCompQhIso_hom_naturality g
  have hMap : v ≫ e.hom = Qhd.map p.hom ≫ Qhd.map t ≫ e.hom :=
    Eq.trans (congrArg (fun k : U₀ ⟶ U₂ => k ≫ e.hom) (Qhd.map_comp p.hom t))
      (Category.assoc (Qhd.map p.hom) (Qhd.map t) e.hom)
  have hp : Qhd.map p.inv ≫ v ≫ e.hom = Qhd.map t ≫ e.hom :=
    Eq.trans (congrArg (fun k : U₀ ⟶ W => Qhd.map p.inv ≫ k) hMap)
      ((Qhd.mapIso p).inv_hom_id_assoc (Qhd.map t ≫ e.hom))
  have hTail : d.inv ≫ Qhd.map p.inv ≫ v ≫ e.hom = z :=
    Eq.trans (congrArg (fun k : U₁ ⟶ W => d.inv ≫ k) (Eq.trans hp hNat))
      (d.inv_hom_id_assoc z)
  have hAssoc :
      (x ≫ y ≫ d.inv ≫ Qhd.map p.inv) ≫ v ≫ e.hom =
        x ≫ y ≫ d.inv ≫ Qhd.map p.inv ≫ v ≫ e.hom :=
    Eq.trans (Category.assoc x (y ≫ d.inv ≫ Qhd.map p.inv) (v ≫ e.hom))
      (congrArg (fun k : B ⟶ W => x ≫ k)
        (Eq.trans (Category.assoc y (d.inv ≫ Qhd.map p.inv) (v ≫ e.hom))
          (congrArg (fun k : V ⟶ W => y ≫ k)
            (Category.assoc d.inv (Qhd.map p.inv) (v ≫ e.hom)))))
  have hRight : b ≫ v ≫ e.hom = x ≫ y ≫ z :=
    Eq.trans (congrArg (fun k : A ⟶ U₀ => k ≫ v ≫ e.hom) hb)
      (Eq.trans hAssoc (congrArg (fun k : V ⟶ W => x ≫ y ≫ k) hTail))
  change P.map l ≫ a = b ≫ v ≫ r
  exact Eq.trans (congrArg (fun k : A ⟶ B => k ≫ a) hl)
    (Eq.trans (congrArg (fun k : B ⟶ W => x ≫ k) ha)
      (Eq.trans hRight.symm (congrArg (fun k : U₂ ⟶ W => b ≫ v ≫ k) hr.symm)))

end CategoryTheory.Functor
