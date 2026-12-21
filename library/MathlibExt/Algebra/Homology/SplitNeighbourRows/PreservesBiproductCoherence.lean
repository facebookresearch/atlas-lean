/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Iso
public import MathlibExt.Algebra.Homology.SplitNeighbourRows.PreservesBiproduct

/-!
# Coherence of original iso and local-biproduct row transport

The row values retain functor identities and composition. Original complex isomorphisms
retain their own identities and composition, and coefficients commute with the actual
term isomorphism while preserving the same two boundary-row biproducts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD uE vE w

namespace HomologicalComplex.NeighbourSplitRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} {K L M : HomologicalComplex C c}
  (R : NeighbourSplitRows K)

/-- The original identity iso retains all actual row data. -/
lemma ofIso_refl : R.ofIso (Iso.refl K) = R := by
  cases R
  simp only [ofIso, Hom.isoApp, Functor.mapIso_hom, Functor.mapIso_inv,
    Iso.refl_hom, Iso.refl_inv, HomologicalComplex.id_f,
    Category.id_comp, Category.comp_id]

/-- Original iso composition retains the composed term transport. -/
lemma ofIso_trans (e : K ≅ L) (f : L ≅ M) :
    (R.ofIso e).ofIso f = R.ofIso (e ≪≫ f) := by
  cases R
  simp only [ofIso, Hom.isoApp, Functor.mapIso_hom, Functor.mapIso_inv,
    Iso.trans_hom, Iso.trans_inv, Functor.map_comp, HomologicalComplex.comp_f,
    Category.assoc]

/-- Identity coefficients retain the original rows for any actual identity-bicone witnesses. -/
lemma mapOfIsBinaryBilimits_id
    (h₁ : ∀ i, ((𝟭 C).mapBinaryBicone (R.boundarySplitting i).binaryBicone).IsBilimit)
    (h₂ : ∀ i, ((𝟭 C).mapBinaryBicone (R.termSplitting i).binaryBicone).IsBilimit) :
    R.mapOfIsBinaryBilimits (𝟭 C) h₁ h₂ = R := rfl

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  (G : D ⥤ E) [G.PreservesZeroMorphisms]
  (h₁ : ∀ i, (F.mapBinaryBicone (R.boundarySplitting i).binaryBicone).IsBilimit)
  (h₂ : ∀ i, (F.mapBinaryBicone (R.termSplitting i).binaryBicone).IsBilimit)

/-- Composed coefficients retain the original twice-mapped row values and endpoint data. -/
lemma mapOfIsBinaryBilimits_comp
    (h₁G : ∀ i, (G.mapBinaryBicone
      ((R.mapOfIsBinaryBilimits F h₁ h₂).boundarySplitting i).binaryBicone).IsBilimit)
    (h₂G : ∀ i, (G.mapBinaryBicone
      ((R.mapOfIsBinaryBilimits F h₁ h₂).termSplitting i).binaryBicone).IsBilimit)
    (h₁FG : ∀ i, ((F ⋙ G).mapBinaryBicone (R.boundarySplitting i).binaryBicone).IsBilimit)
    (h₂FG : ∀ i, ((F ⋙ G).mapBinaryBicone (R.termSplitting i).binaryBicone).IsBilimit) :
    (R.mapOfIsBinaryBilimits F h₁ h₂).mapOfIsBinaryBilimits G h₁G h₂G =
      R.mapOfIsBinaryBilimits (F ⋙ G) h₁FG h₂FG := rfl

/-- Coefficients commute with the actual original complex iso under the same local pairs. -/
lemma mapOfPreservesBiproducts_ofIso
    [∀ i, PreservesBinaryBiproduct (R.B i) (R.H i) F]
    [∀ i, PreservesBinaryBiproduct (R.Z i) (R.D i) F] (e : K ≅ L) :
    (R.ofIso e).mapOfPreservesBiproducts F =
      (R.mapOfPreservesBiproducts F).ofIso ((F.mapHomologicalComplex c).mapIso e) := by
  cases R
  simp only [ofIso, mapOfPreservesBiproducts, mapOfIsBinaryBilimits,
    ShortComplex.Splitting.mapOfIsBinaryBilimit, Hom.isoApp,
    Functor.mapIso_hom, Functor.mapIso_inv, F.map_comp, Category.assoc]

end HomologicalComplex.NeighbourSplitRows
