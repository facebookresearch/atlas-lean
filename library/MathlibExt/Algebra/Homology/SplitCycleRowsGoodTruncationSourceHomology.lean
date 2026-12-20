/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitCycleRowsGoodTruncationUnopNaturality
public import MathlibExt.Algebra.Homology.SplitCycleRowsStructuralHomology

/-!
# The original native homology factor in the lowest-degree comparison

The original supplied H object is compared with native original homology
by its earned structural chart. The truncated source chart is the inverse
of the actual retained cochain homology projection followed by this native
unop factor. This exposes the original homology map before applying F.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex₂

namespace HomologicalComplex.SplitCycleRows

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {K : ChainComplex Cᵒᵖ ℤ} {e : ℤ ≃ ℤ} (R : SplitCycleRows K e) (n : ℤ)

/-- The actual original native homology-unop chart followed by the earned structural chart. -/
def unopStructuralHomologyIso (i : ℤ) : K.unop.homology i ≅ (R.H i).unop :=
  HomologicalComplex.homologyUnop K i ≪≫ (R.structuralHomologyIso i).symm.unop

/-- The native endpoint data equal the earned structural chart after unop. -/
lemma goodTruncUnopStructuralHomologyIso_eq_native :
    R.goodTruncUnopStructuralHomologyIso n =
      HomologicalComplex.homologyUnop (rowGoodTruncGE K n) n ≪≫
        ((R.goodTruncGE n).structuralHomologyIso n).symm.unop := by
  rw [goodTruncUnopStructuralHomologyIso,
    ((R.goodTruncGE n).endpointHomologyData n).unop_left_homologyIso,
    ← (R.goodTruncGE n).structuralHomologyIso_eq_endpointHomologyData n]

/-- The actual cochain projection is an isomorphism on its retained endpoint homology. -/
def goodTruncUnopProjectionHomologyIso :
    K.unop.homology n ≅ (rowGoodTruncGE K n).unop.homology n :=
  asIso (homologyMap (K.unop.πTruncGE n) n)

/-- The source endpoint chart has the actual original native homology projection square. -/
lemma goodTruncUnopOriginalHomologyIso_projection :
    R.goodTruncUnopProjectionHomologyIso n ≪≫ R.goodTruncUnopOriginalHomologyIso n =
      R.unopStructuralHomologyIso n := by
  apply Iso.ext
  have hu : (homologyMap (rowGoodTruncGEι K n) n).unop ≫
      ((R.goodTruncGE n).structuralHomologyIso n).inv.unop ≫
        (R.goodTruncHomologyIso n n (le_refl n)).inv.unop =
          (R.structuralHomologyIso n).inv.unop := by
    simpa only [unop_comp, Category.assoc] using congrArg Quiver.Hom.unop
      (R.goodTrunc_structuralHomologyIso_inverse_square n n (le_refl n))
  have hn : homologyMap (K.unop.πTruncGE n) n ≫
      (HomologicalComplex.homologyUnop (rowGoodTruncGE K n) n).hom =
        (HomologicalComplex.homologyUnop K n).hom ≫
          (homologyMap (rowGoodTruncGEι K n) n).unop := by
    have h := HomologicalComplex.homologyUnop_hom_naturality_down (rowGoodTruncGEι K n) n
    rw [rowGoodTruncGEInclusion_unop] at h
    exact h
  rw [goodTruncUnopOriginalHomologyIso, R.goodTruncUnopStructuralHomologyIso_eq_native]
  change homologyMap (K.unop.πTruncGE n) n ≫
      (((HomologicalComplex.homologyUnop (rowGoodTruncGE K n) n).hom ≫
        ((R.goodTruncGE n).structuralHomologyIso n).inv.unop) ≫
          (R.goodTruncHomologyIso n n (le_refl n)).inv.unop) =
      (HomologicalComplex.homologyUnop K n).hom ≫ (R.structuralHomologyIso n).inv.unop
  simp only [Category.assoc]
  calc
    _ = (homologyMap (K.unop.πTruncGE n) n ≫
        (HomologicalComplex.homologyUnop (rowGoodTruncGE K n) n).hom) ≫
          (((R.goodTruncGE n).structuralHomologyIso n).inv.unop ≫
            (R.goodTruncHomologyIso n n (le_refl n)).inv.unop) := by
      simp only [Category.assoc]
    _ = (HomologicalComplex.homologyUnop K n).hom ≫
        ((homologyMap (rowGoodTruncGEι K n) n).unop ≫
          ((R.goodTruncGE n).structuralHomologyIso n).inv.unop ≫
            (R.goodTruncHomologyIso n n (le_refl n)).inv.unop) := by
      rw [hn]
      simp only [Category.assoc]
    _ = _ := by rw [hu]

/-- The source endpoint chart explicitly retains the inverse original cochain homology map. -/
lemma goodTruncUnopOriginalHomologyIso_eq_source :
    R.goodTruncUnopOriginalHomologyIso n =
      (R.goodTruncUnopProjectionHomologyIso n).symm ≪≫
        HomologicalComplex.homologyUnop K n ≪≫ (R.structuralHomologyIso n).symm.unop := by
  have h := congrArg Iso.hom (R.goodTruncUnopOriginalHomologyIso_projection n)
  dsimp only [unopStructuralHomologyIso, Iso.trans_hom, Iso.symm_hom, Iso.unop_hom] at h
  apply Iso.ext
  apply (cancel_epi (R.goodTruncUnopProjectionHomologyIso n).hom).1
  simpa only [Iso.trans_hom, Iso.symm_hom, Iso.unop_hom, Category.assoc,
    Iso.hom_inv_id_assoc] using h

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- The canonical lowest-degree comparison keeps the original projection and structural
source factor. -/
@[reassoc]
lemma goodTrunc_lowestDegree_original_source_characteristic :
    homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (K.unop.πTruncGE n)) n ≫
      (F.lowestDegreeHomologyIso (rowGoodTruncGE K n).unop n).hom ≫
        F.map (R.goodTruncUnopProjectionHomologyIso n).inv ≫
          F.map (HomologicalComplex.homologyUnop K n).hom ≫
            F.map (R.structuralHomologyIso n).inv.unop =
      (R.unopMapHomologyIso F n).hom := by
  have h := R.goodTruncUnopMapHomologyIso_projection F n n (le_refl n)
  rw [R.goodTruncUnopMapHomologyIso_at F n,
    R.goodTruncUnopOriginalHomologyIso_eq_source] at h
  simpa only [Iso.trans_hom, Iso.symm_hom, Iso.unop_hom, Functor.mapIso_hom,
    F.map_comp, Category.assoc] using h

end HomologicalComplex.SplitCycleRows
