/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitCycleRowsLowestHomologyComparison

/-!
# The actual cochain projection square for the mapped split-row chart

The opposite-row inclusion unops to the native cochain good-truncation
projection. The already computed split-row homology square therefore gives
the corresponding cochain projection square after retaining the canonical
native homology-unop factors. Only the truncated row uses a strict bound.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex₂

namespace HomologicalComplex

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

/-- Native homology-unop factors are natural in the actual original complex morphism. -/
@[reassoc]
lemma homologyUnop_hom_naturality_down {K L : ChainComplex Cᵒᵖ ℤ}
    (f : K ⟶ L) (i : ℤ) :
    homologyMap ((unopFunctor C (ComplexShape.down ℤ)).map f.op) i ≫
        (homologyUnop K i).hom =
      (homologyUnop L i).hom ≫ (homologyMap f i).unop := by
  let g := (unopFunctor C (ComplexShape.down ℤ)).map f.op
  have h := homologyOp_hom_naturality g i
  change homologyMap f i ≫ (L.unop.homologyOp i).hom =
    (K.unop.homologyOp i).hom ≫ (homologyMap g i).op at h
  simpa only [homologyUnop, Iso.unop_hom, unop_comp, Quiver.Hom.unop_op] using
    (congrArg Quiver.Hom.unop h).symm

namespace SplitCycleRows

variable {K : ChainComplex Cᵒᵖ ℤ} {e : ℤ ≃ ℤ} (R : SplitCycleRows K e)
  (F : C ⥤ D) [F.Additive]

/-- The original supplied mapped split-row homology chart with its actual native unop factor. -/
def unopMapHomologyIso (i : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.unop).homology i ≅
      F.obj (R.H i).unop :=
  homologyUnop ((F.op.mapHomologicalComplex (ComplexShape.down ℤ)).obj K) i ≪≫
    (R.mapHomologyIso F.op i).symm.unop

/-- The truncated supplied chart targets the original retained homology family. -/
def goodTruncUnopMapHomologyIso (n i : ℤ) (hi : n ≤ i) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (rowGoodTruncGE K n).unop).homology i ≅ F.obj (R.H i).unop :=
  (R.goodTruncGE n).unopMapHomologyIso F i ≪≫
    F.mapIso (R.goodTruncHomologyIso n i hi).symm.unop

/-- Inverse split charts retain the computed actual original-row homology square. -/
lemma goodTrunc_mapHomologyIso_inverse_square (n i : ℤ) (hi : n ≤ i) :
    (F.op.mapIso (R.goodTruncHomologyIso n i hi)).inv ≫
        ((R.goodTruncGE n).mapHomologyIso F.op i).inv ≫
          homologyMap ((F.op.mapHomologicalComplex (ComplexShape.down ℤ)).map
            (rowGoodTruncGEι K n)) i =
      (R.mapHomologyIso F.op i).inv := by
  let h := homologyMap ((F.op.mapHomologicalComplex (ComplexShape.down ℤ)).map
    (rowGoodTruncGEι K n)) i
  let E := (R.goodTruncGE n).mapHomologyIso F.op i
  let E' := R.mapHomologyIso F.op i
  let q := F.op.mapIso (R.goodTruncHomologyIso n i hi)
  apply (cancel_mono E'.hom).1
  simp only [Category.assoc, E'.inv_hom_id]
  rw [R.goodTrunc_mapHomologyIso_naturality n F i,
    ← R.goodTruncHomologyIso_hom n i hi]
  change q.inv ≫ E.inv ≫ E.hom ≫ q.hom = 𝟙 _
  rw [E.inv_hom_id_assoc, q.inv_hom_id]

/-- The computed inverse split square unops to the actual cochain target-family square. -/
lemma goodTrunc_unop_inverse_square (n i : ℤ) (hi : n ≤ i) :
    (homologyMap ((F.op.mapHomologicalComplex (ComplexShape.down ℤ)).map
      (rowGoodTruncGEι K n)) i).unop ≫
        ((R.goodTruncGE n).mapHomologyIso F.op i).inv.unop ≫
          F.map (R.goodTruncHomologyIso n i hi).inv.unop =
      (R.mapHomologyIso F.op i).inv.unop := by
  simpa only [unop_comp, Category.assoc, Functor.mapIso_inv] using
    congrArg Quiver.Hom.unop (R.goodTrunc_mapHomologyIso_inverse_square F n i hi)

/-- The actual native cochain projection commutes with the normalized supplied split chart. -/
@[reassoc]
lemma goodTruncUnopMapHomologyIso_projection (n i : ℤ) (hi : n ≤ i) :
    homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (K.unop.πTruncGE n)) i ≫ (R.goodTruncUnopMapHomologyIso F n i hi).hom =
        (R.unopMapHomologyIso F i).hom := by
  let f := (F.op.mapHomologicalComplex (ComplexShape.down ℤ)).map (rowGoodTruncGEι K n)
  let M := (F.op.mapHomologicalComplex (ComplexShape.down ℤ)).obj K
  let N := (F.op.mapHomologicalComplex (ComplexShape.down ℤ)).obj (rowGoodTruncGE K n)
  have hn : homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (K.unop.πTruncGE n)) i ≫ (homologyUnop N i).hom =
        (homologyUnop M i).hom ≫ (homologyMap f i).unop := by
    have h := homologyUnop_hom_naturality_down f i
    change homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((unopFunctor C (ComplexShape.down ℤ)).map (rowGoodTruncGEι K n).op)) i ≫
        (homologyUnop N i).hom = _ at h
    rw [rowGoodTruncGEInclusion_unop] at h
    exact h
  dsimp only [goodTruncUnopMapHomologyIso, unopMapHomologyIso, Iso.trans_hom,
    Iso.symm_hom, Iso.unop_hom, Functor.mapIso_hom]
  simp only [Category.assoc]
  calc
    _ = (homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (K.unop.πTruncGE n)) i ≫ (homologyUnop N i).hom) ≫
          (((R.goodTruncGE n).mapHomologyIso F.op i).inv.unop ≫
            F.map (R.goodTruncHomologyIso n i hi).inv.unop) := by
      simp only [Category.assoc]
    _ = (homologyUnop M i).hom ≫
        ((homologyMap f i).unop ≫ ((R.goodTruncGE n).mapHomologyIso F.op i).inv.unop ≫
          F.map (R.goodTruncHomologyIso n i hi).inv.unop) := by
      rw [hn]
      simp only [Category.assoc]
    _ = _ := by rw [R.goodTrunc_unop_inverse_square F n i hi]

/-- The endpoint normalized chart is the actual previously constructed lowest-degree chart. -/
lemma goodTruncUnopMapHomologyIso_at [PreservesFiniteLimits F] (n : ℤ) :
    R.goodTruncUnopMapHomologyIso F n n (le_refl n) =
      F.lowestDegreeHomologyIso (rowGoodTruncGE K n).unop n ≪≫
        F.mapIso (R.goodTruncUnopOriginalHomologyIso n) :=
  R.goodTruncMappedUnopOriginalHomologyIso_eq_lowestDegree n F

end SplitCycleRows
end HomologicalComplex
