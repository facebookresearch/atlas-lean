/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
meta import Lean.Elab.Tactic.Omega

/-!
# Mapping-cone triangles in the bounded-below cochain category

The cone of a map between bounded-below cochain complexes is bounded below.
The native cone triangle therefore lifts to that full subcategory. Applying
the bounded-below homotopy quotient gives a distinguished triangle, whose
inclusion is isomorphic to the original native mapping-cone triangle.
All three arrows, including the signed third arrow, are retained.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Pretriangulated

universe u v

namespace CochainComplex.Plus

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The native cone with its lower bound obtained from the two given complex bounds. -/
def mappingCone {K L : CochainComplex.Plus C} (f : K ⟶ L) : CochainComplex.Plus C :=
  ⟨CochainComplex.mappingCone f.hom, by
    obtain ⟨a, ha⟩ := K.property
    obtain ⟨b, hb⟩ := L.property
    let _ := ha
    let _ := hb
    exact ⟨min (a - 1) b, CochainComplex.isStrictlyGE_mappingCone f.hom a b _
      (by omega) (by omega)⟩⟩

/-- The cone triangle with the original bounded-below map and native signed third arrow. -/
def mappingConeTriangle {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    Triangle (CochainComplex.Plus C) :=
  Triangle.mk f
    (show L ⟶ mappingCone f from
      ObjectProperty.homMk (CochainComplex.mappingCone.inr f.hom))
    (show mappingCone f ⟶ K⟦(1 : ℤ)⟧ from
      ObjectProperty.homMk ((show (mappingCone f).obj ⟶ K.obj⟦(1 : ℤ)⟧ from
        (CochainComplex.mappingCone.triangle f.hom).mor₃) ≫
          ((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app K))

/-- Forgetting lower-bound proofs identifies the lifted triangle with the native cone triangle. -/
def mappingConeTriangleForgetIso {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (CochainComplex.Plus.ι C).mapTriangle.obj (mappingConeTriangle f) ≅
      CochainComplex.mappingCone.triangle f.hom :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      change f.hom ≫ 𝟙 L.obj = 𝟙 K.obj ≫ f.hom
      simp only [Category.comp_id, Category.id_comp])
    (by
      let i : L.obj ⟶ CochainComplex.mappingCone f.hom :=
        CochainComplex.mappingCone.inr f.hom
      change i ≫ 𝟙 (CochainComplex.mappingCone f.hom) = 𝟙 L.obj ≫ i
      exact Eq.trans (Category.comp_id i) (Category.id_comp i).symm)
    (by
      let e : (K⟦(1 : ℤ)⟧).obj ≅ K.obj⟦(1 : ℤ)⟧ :=
        ((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).app K
      let δ : CochainComplex.mappingCone f.hom ⟶ K.obj⟦(1 : ℤ)⟧ :=
        (CochainComplex.mappingCone.triangle f.hom).mor₃
      let k : K.obj⟦(1 : ℤ)⟧ ⟶ K.obj⟦(1 : ℤ)⟧ :=
        (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map (𝟙 K.obj : K.obj ⟶ K.obj)
      change ((δ ≫ e.inv) ≫ e.hom) ≫ k = 𝟙 (CochainComplex.mappingCone f.hom) ≫ δ
      have hk : k = 𝟙 (K.obj⟦(1 : ℤ)⟧) :=
        (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map_id K.obj
      have hIdentity : ((δ ≫ e.inv) ≫ e.hom) ≫ k = (δ ≫ e.inv) ≫ e.hom :=
        Eq.trans (congrArg (fun z : K.obj⟦(1 : ℤ)⟧ ⟶ K.obj⟦(1 : ℤ)⟧ =>
          ((δ ≫ e.inv) ≫ e.hom) ≫ z) hk) (Category.comp_id _)
      have hShift : (δ ≫ e.inv) ≫ e.hom = δ :=
        Eq.trans (Category.assoc δ e.inv e.hom)
          (Eq.trans (congrArg (fun z : K.obj⟦(1 : ℤ)⟧ ⟶ K.obj⟦(1 : ℤ)⟧ =>
            δ ≫ z) e.inv_hom_id) (Category.comp_id δ))
      exact Eq.trans hIdentity (Eq.trans hShift (Category.id_comp δ).symm))

/-- The cone triangle in the homotopy category of bounded-below complexes. -/
def mappingConeTriangleh {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    Triangle (HomotopyCategory.Plus C) :=
  (HomotopyCategory.Plus.quotient C).mapTriangle.obj (mappingConeTriangle f)

/-- The homotopy inclusion preserves all three native cone arrows through the canonical
quotient/inclusion and mapped-triangle comparisons. -/
def mappingConeTrianglehForgetIso {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (HomotopyCategory.Plus.ι C).mapTriangle.obj (mappingConeTriangleh f) ≅
      CochainComplex.mappingCone.triangleh f.hom :=
  ((Functor.mapTriangleCompIso (HomotopyCategory.Plus.quotient C)
    (HomotopyCategory.Plus.ι C)).app (mappingConeTriangle f)).symm ≪≫
    (Functor.mapTriangleIso (HomotopyCategory.Plus.quotientCompιIso C)).app
      (mappingConeTriangle f) ≪≫
    (Functor.mapTriangleCompIso (CochainComplex.Plus.ι C)
      (HomotopyCategory.quotient C (.up ℤ))).app (mappingConeTriangle f) ≪≫
    (HomotopyCategory.quotient C (.up ℤ)).mapTriangle.mapIso
      (mappingConeTriangleForgetIso f)

/-- The lifted cone triangle is distinguished, by reflection through the native full inclusion. -/
theorem mappingConeTriangleh_distinguished {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    mappingConeTriangleh f ∈ distTriang (HomotopyCategory.Plus C) :=
  ((HomotopyCategory.Plus.ι C).map_distinguished_iff (mappingConeTriangleh f)).1
    (isomorphic_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished f.hom)
      _ (mappingConeTrianglehForgetIso f))

end CochainComplex.Plus
