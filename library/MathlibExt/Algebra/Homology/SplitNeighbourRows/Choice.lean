/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Maps

/-!
# Choice comparison of split-neighbour models

Two actual row choices on one complex give a comparison by the original identity map.
The native middle-complex homotopy proves inverse and cocycle laws. Projection and section
compatibility are stated as explicit homotopies, with no false strict chain-map square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.NeighbourSplitRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex C c}
  (R S T : NeighbourSplitRows K)

/-- The original identity induces the comparison between two choices of model. -/
def comparison : (zeroDifferentialFunctor c).obj R.H ≅ (zeroDifferentialFunctor c).obj S.H :=
  R.modelIso S (HomotopyEquiv.refl K)

/-- The comparison map retains its actual source section and target projection. -/
lemma comparison_hom :
    (R.comparison S).hom = R.section ≫ S.projection := by
  simp only [comparison, modelIso, modelMap, HomotopyEquiv.refl_hom, Category.id_comp]

/-- The comparison inverse uses the target section and source projection. -/
lemma comparison_inv :
    (R.comparison S).inv = S.section ≫ R.projection := by
  simp only [comparison, modelIso, modelMap, HomotopyEquiv.refl_inv, Category.id_comp]

/-- The model comparison between a choice and itself is the identity. -/
lemma comparison_refl : R.comparison R = Iso.refl ((zeroDifferentialFunctor c).obj R.H) := by
  apply Iso.ext
  change (R.comparison R).hom = 𝟙 ((zeroDifferentialFunctor c).obj R.H)
  rw [R.comparison_hom, R.section_projection]

/-- Reversing choices gives the inverse of the actual model comparison. -/
lemma comparison_symm : (R.comparison S).symm = S.comparison R := by
  apply Iso.ext
  rw [Iso.symm_hom, R.comparison_inv, S.comparison_hom]

/-- Three model choices satisfy an actual isomorphism cocycle. -/
lemma comparison_cocycle : R.comparison S ≪≫ S.comparison T = R.comparison T := by
  apply Iso.ext
  change (R.comparison S).hom ≫ (S.comparison T).hom = (R.comparison T).hom
  simp only [comparison, modelIso, HomotopyEquiv.refl_hom]
  simpa only [Category.id_comp] using (R.modelMap_comp S T (𝟙 K) (𝟙 K)).symm

/-- The comparison follows the original projected cycle components. -/
lemma comparison_hom_f (i : ι) :
    (R.comparison S).hom.f i =
      (R.boundarySplitting i).s ≫ R.z i ≫
        (S.termSplitting i).r ≫ S.p i := by
  rw [R.comparison_hom]
  change ((R.boundarySplitting i).s ≫ R.z i) ≫ ((S.termSplitting i).r ≫ S.p i) = _
  exact Category.assoc (R.boundarySplitting i).s (R.z i) ((S.termSplitting i).r ≫ S.p i)

/-- The original target projection is homotopic to projection through the comparison. -/
def comparisonProjectionHomotopy :
    Homotopy S.projection (R.projection ≫ (R.comparison S).hom) := by
  simpa only [R.comparison_hom, Category.assoc, Category.id_comp] using
    R.homotopyIdProjector.compRight S.projection

/-- The source section is homotopic to the section through the comparison. -/
def comparisonSectionHomotopy :
    Homotopy R.section ((R.comparison S).hom ≫ S.section) := by
  simpa only [R.comparison_hom, Category.assoc, Category.comp_id] using
    S.homotopyIdProjector.compLeft R.section

variable (U V : NeighbourSplitRows L)

/-- Original chain maps commute with independent source and target model choices. -/
lemma modelMap_choice_square (f : K ⟶ L) :
    (R.comparison S).hom ≫ S.modelMap V f =
      R.modelMap U f ≫ (U.comparison V).hom := by
  have h₁ : R.modelMap S (𝟙 K) ≫ S.modelMap V f = R.modelMap V f := by
    simpa only [Category.id_comp] using (R.modelMap_comp S V (𝟙 K) f).symm
  have h₂ : R.modelMap V f = R.modelMap U f ≫ U.modelMap V (𝟙 L) := by
    simpa only [Category.comp_id] using R.modelMap_comp U V f (𝟙 L)
  simpa only [comparison, modelIso, HomotopyEquiv.refl_hom] using h₁.trans h₂

/-- Equal source and target model choices give the original model map square. -/
lemma modelMap_choice_self (f : K ⟶ L) :
    (R.comparison R).hom ≫ R.modelMap U f = R.modelMap U f ≫ (U.comparison U).hom := by
  rw [R.comparison_refl, U.comparison_refl]
  simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]

end HomologicalComplex.NeighbourSplitRows
