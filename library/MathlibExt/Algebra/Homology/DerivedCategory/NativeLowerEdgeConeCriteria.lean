/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

import Mathlib.Tactic

/-!
# Native cone criteria for lower-edge truncation

The native localization triangles and homology factors identify the original
cochain homology map with its localized homology map. The native triangle
criteria then prove the cone-map quasi-isomorphism and the adjacent cone
vanishing criterion. No triangulatedness of a desired derived functor is
assumed.
-/

@[expose] public noncomputable section

namespace CochainComplex.LowerEdge

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

set_option quotPrecheck false in
local notation "P" => HomotopyCategory.quotient C (ComplexShape.up ℤ)
set_option quotPrecheck false in
local notation "QhC" => DerivedCategory.Qh (C := C)

variable (C) in
private def quotientHomologyNatIso (i : ℤ) :
    (P ⋙ QhC) ⋙ DerivedCategory.homologyFunctor C i ≅
      HomologicalComplex.homologyFunctor C (.up ℤ) i :=
  Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso C) _ ≪≫
    DerivedCategory.homologyFunctorFactors C i

/-- The original commutative cone square gives a quasi-isomorphism when its
original side maps are quasi-isomorphisms. The proof uses actual Qh triangles. -/
lemma quasiIso_mappingCone_map
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
    (h : f ≫ b = a ≫ g) (ha : QuasiIso a) (hb : QuasiIso b) :
    QuasiIso (mappingCone.map f g a b h) := by
  let s := (P).mapTriangle.map (mappingCone.triangleMap f g a b h)
  let t := (QhC).mapTriangle.map s
  have hT : (QhC).mapTriangle.obj (mappingCone.triangleh f) ∈
      distTriang (DerivedCategory C) :=
    (QhC).map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished f)
  have hT' : (QhC).mapTriangle.obj (mappingCone.triangleh g) ∈
      distTriang (DerivedCategory C) :=
    (QhC).map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished g)
  rw [← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    ← DerivedCategory.isIso_Qh_map_iff] at ha hb ⊢
  exact isIso₃_of_isIso₁₂ t hT hT' ha hb

private def derivedConeTriangle
    {K L : CochainComplex C ℤ} (f : K ⟶ L) : Triangle (DerivedCategory C) :=
  (QhC).mapTriangle.obj (mappingCone.triangleh f)

private lemma derivedConeTriangle_distinguished
    {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    derivedConeTriangle f ∈ distTriang (DerivedCategory C) :=
  (QhC).map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished f)

/-- Adjacent original cone homology vanishing earns invertibility of the
original homology map through native Mono/Epi sequence criteria. -/
lemma isIso_homologyMap_of_adjacent_mappingCone_isZero
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (i : ℤ)
    (hprev : IsZero ((mappingCone f).homology (i - 1)))
    (hcurr : IsZero ((mappingCone f).homology i)) :
    IsIso (HomologicalComplex.homologyMap f i) := by
  let T := derivedConeTriangle f
  have hT : T ∈ distTriang (DerivedCategory C) := derivedConeTriangle_distinguished f
  have hprev' : IsZero ((DerivedCategory.homologyFunctor C (i - 1)).obj T.obj₃) :=
    hprev.of_iso ((quotientHomologyNatIso C (i - 1)).app (mappingCone f))
  have hcurr' : IsZero ((DerivedCategory.homologyFunctor C i).obj T.obj₃) :=
    hcurr.of_iso ((quotientHomologyNatIso C i).app (mappingCone f))
  letI : Epi ((DerivedCategory.homologyFunctor C i).map T.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT i).2
      (hcurr'.eq_of_tgt _ _)
  letI : Mono ((DerivedCategory.homologyFunctor C i).map T.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i
      (by omega)).2 (hprev'.eq_of_src _ _)
  exact (NatIso.isIso_map_iff (quotientHomologyNatIso C i) f).mp
    (isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor C i).map T.mor₁))

/-- The complementary native adjacent criterion controls the original cone
homology from an epimorphism and the following monomorphism. -/
lemma isZero_mappingCone_homology_of_epi_mono
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (i : ℤ)
    (he : Epi (HomologicalComplex.homologyMap f i))
    (hm : Mono (HomologicalComplex.homologyMap f (i + 1))) :
    IsZero ((mappingCone f).homology i) := by
  let T := derivedConeTriangle f
  have hT : T ∈ distTriang (DerivedCategory C) := derivedConeTriangle_distinguished f
  have he' : Epi ((DerivedCategory.homologyFunctor C i).map T.mor₁) := by
    change Epi (((P ⋙ QhC) ⋙ DerivedCategory.homologyFunctor C i).map f)
    rw [← NatIso.naturality_2 (quotientHomologyNatIso C i) f, epi_comp_iff_of_epi,
      epi_comp_iff_of_isIso]
    exact he
  have hm' : Mono ((DerivedCategory.homologyFunctor C (i + 1)).map T.mor₁) := by
    change Mono (((P ⋙ QhC) ⋙ DerivedCategory.homologyFunctor C (i + 1)).map f)
    rw [← NatIso.naturality_2 (quotientHomologyNatIso C (i + 1)) f, mono_comp_iff_of_isIso,
      mono_comp_iff_of_mono]
    exact hm
  have h₂ : (DerivedCategory.homologyFunctor C i).map T.mor₂ = 0 :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT i).1 he'
  have hδ : DerivedCategory.HomologySequence.δ T i (i + 1) (by omega) = 0 :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT i (i + 1)
      (by omega)).1 hm'
  letI : Epi ((DerivedCategory.homologyFunctor C i).map T.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1)
      (by omega)).2 hδ
  have hz : IsZero ((DerivedCategory.homologyFunctor C i).obj T.obj₃) := by
    apply (IsZero.iff_id_eq_zero _).2
    apply (cancel_epi ((DerivedCategory.homologyFunctor C i).map T.mor₂)).mp
    rw [h₂]
    simp only [zero_comp]
  exact hz.of_iso ((quotientHomologyNatIso C i).app (mappingCone f)).symm

/-- The lower truncation projection has original cone ceiling n-2. Its
cohomological truncation bound is derived from native constructors. -/
lemma isZero_mappingCone_πTruncGE_above
    (K : CochainComplex C ℤ) (n i : ℤ) (hi : n - 2 < i) :
    IsZero ((mappingCone (K.πTruncGE n)).homology i) := by
  letI : (K.truncGE n).IsGE n := by infer_instance
  have he : Epi (HomologicalComplex.homologyMap (K.πTruncGE n) i) := by
    by_cases hni : n ≤ i
    · letI : QuasiIsoAt (K.πTruncGE n) i := K.quasiIsoAt_πTruncGE n i hni
      infer_instance
    · have hz : IsZero ((K.truncGE n).homology i) :=
        (K.truncGE n).isZero_of_isGE n i (by omega)
      exact hz.epi (HomologicalComplex.homologyMap (K.πTruncGE n) i)
  have hm : Mono (HomologicalComplex.homologyMap (K.πTruncGE n) (i + 1)) := by
    letI : QuasiIsoAt (K.πTruncGE n) (i + 1) :=
      K.quasiIsoAt_πTruncGE n (i + 1) (by omega)
    infer_instance
  exact isZero_mappingCone_homology_of_epi_mono (K.πTruncGE n) i he hm

/-- Zero current cone homology earns epimorphy of the original homology map. -/
theorem epi_homologyMap_of_isZero_mappingCone
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (i : ℤ)
    (hcone : IsZero ((CochainComplex.mappingCone f).homology i)) :
    Epi (HomologicalComplex.homologyMap f i) := by
  let T := derivedConeTriangle f
  have hT : T ∈ distTriang (DerivedCategory C) := derivedConeTriangle_distinguished f
  let H := DerivedCategory.homologyFunctor C i
  have hz : IsZero (H.obj T.obj₃) :=
    hcone.of_iso ((quotientHomologyNatIso C i).app (CochainComplex.mappingCone f))
  have hm : H.map T.mor₂ = 0 := hz.eq_of_tgt _ _
  change Epi ((HomologicalComplex.homologyFunctor C (.up ℤ) i).map f)
  rw [← NatIso.naturality_1 (quotientHomologyNatIso C i) f, epi_comp_iff_of_epi,
    epi_comp_iff_of_isIso]
  exact (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT i).mpr hm

/-- Zero previous cone homology earns monomorphy of the original homology map. -/
theorem mono_homologyMap_of_isZero_previous_mappingCone
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (i : ℤ)
    (hcone : IsZero ((CochainComplex.mappingCone f).homology (i - 1))) :
    Mono (HomologicalComplex.homologyMap f i) := by
  let T := derivedConeTriangle f
  have hT : T ∈ distTriang (DerivedCategory C) := derivedConeTriangle_distinguished f
  let H := DerivedCategory.homologyFunctor C (i - 1)
  have hz : IsZero (H.obj T.obj₃) :=
    hcone.of_iso ((quotientHomologyNatIso C (i - 1)).app (CochainComplex.mappingCone f))
  have hδ : DerivedCategory.HomologySequence.δ T (i - 1) i (by omega) = 0 :=
    hz.eq_of_src _ _
  change Mono ((HomologicalComplex.homologyFunctor C (.up ℤ) i).map f)
  rw [← NatIso.naturality_1 (quotientHomologyNatIso C i) f, mono_comp_iff_of_isIso,
    mono_comp_iff_of_mono]
  exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff
    T hT (i - 1) i (by omega)).mpr hδ

/-- Failure of epimorphy at the original edge detects nonzero current cone homology. -/
theorem not_isZero_mappingCone_homology_of_not_epi
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (i : ℤ)
    (h : ¬ Epi (HomologicalComplex.homologyMap f i)) :
    ¬ IsZero ((CochainComplex.mappingCone f).homology i) := by
  intro hcone
  exact h (epi_homologyMap_of_isZero_mappingCone f i hcone)

/-- Failure of monomorphy at the original edge detects nonzero previous cone homology. -/
theorem not_isZero_previous_mappingCone_homology_of_not_mono
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (i : ℤ)
    (h : ¬ Mono (HomologicalComplex.homologyMap f i)) :
    ¬ IsZero ((CochainComplex.mappingCone f).homology (i - 1)) := by
  intro hcone
  exact h (mono_homologyMap_of_isZero_previous_mappingCone f i hcone)

end CochainComplex.LowerEdge
