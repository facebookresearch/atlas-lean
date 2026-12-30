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

private def quotientHomologyIso (K : CochainComplex C ℤ) (i : ℤ) :
    (DerivedCategory.homologyFunctor C i).obj ((QhC).obj ((P).obj K)) ≅ K.homology i :=
  (DerivedCategory.homologyFunctor C i).mapIso
      ((DerivedCategory.quotientCompQhIso C).app K) ≪≫
    (DerivedCategory.homologyFunctorFactors C i).app K

private lemma quotientHomologyIso_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (i : ℤ) :
    (quotientHomologyIso K i).hom ≫ HomologicalComplex.homologyMap f i =
      (DerivedCategory.homologyFunctor C i).map ((QhC).map ((P).map f)) ≫
        (quotientHomologyIso L i).hom := by
  let H := DerivedCategory.homologyFunctor C i
  have hc : H.map ((QhC).map ((P).map f)) ≫
      H.map ((DerivedCategory.quotientCompQhIso C).hom.app L) =
    H.map ((DerivedCategory.quotientCompQhIso C).hom.app K) ≫
      H.map (DerivedCategory.Q.map f) := by
    have h := congrArg (fun g => H.map g)
      (DerivedCategory.quotientCompQhIso_hom_naturality f)
    simpa only [Functor.map_comp] using h
  have hf := DerivedCategory.homologyFunctorFactors_hom_naturality f i
  have hs : H.map ((QhC).map ((P).map f)) ≫
      (H.map ((DerivedCategory.quotientCompQhIso C).hom.app L) ≫
        (DerivedCategory.homologyFunctorFactors C i).hom.app L) =
    H.map ((DerivedCategory.quotientCompQhIso C).hom.app K) ≫
      ((DerivedCategory.homologyFunctorFactors C i).hom.app K ≫
        HomologicalComplex.homologyMap f i) := by
    rw [← Category.assoc, hc, Category.assoc, hf]
  change (H.map ((DerivedCategory.quotientCompQhIso C).hom.app K) ≫
      (DerivedCategory.homologyFunctorFactors C i).hom.app K) ≫
        HomologicalComplex.homologyMap f i =
    H.map ((QhC).map ((P).map f)) ≫
      (H.map ((DerivedCategory.quotientCompQhIso C).hom.app L) ≫
        (DerivedCategory.homologyFunctorFactors C i).hom.app L)
  simpa only [Category.assoc] using hs.symm

private lemma quotientHomologyMap_eq_conjugate
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (i : ℤ) :
    (DerivedCategory.homologyFunctor C i).map ((QhC).map ((P).map f)) =
      (quotientHomologyIso K i).hom ≫ HomologicalComplex.homologyMap f i ≫
        (quotientHomologyIso L i).inv := by
  have h := congrArg (fun g => g ≫ (quotientHomologyIso L i).inv)
    (quotientHomologyIso_naturality f i)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h.symm

private lemma homologyMap_eq_quotient_conjugate
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (i : ℤ) :
    HomologicalComplex.homologyMap f i =
      (quotientHomologyIso K i).inv ≫
        (DerivedCategory.homologyFunctor C i).map ((QhC).map ((P).map f)) ≫
          (quotientHomologyIso L i).hom := by
  have h := congrArg (fun g => (quotientHomologyIso K i).inv ≫ g)
    (quotientHomologyIso_naturality f i)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h

private lemma isIso_quotient_map_of_quasiIso
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (hf : QuasiIso f) :
    IsIso ((QhC).map ((P).map f)) := by
  letI : QuasiIso f := hf
  apply (DerivedCategory.isIso_iff C _).2
  intro i
  rw [quotientHomologyMap_eq_conjugate f i]
  infer_instance

private lemma quasiIso_of_isIso_quotient_map
    {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (hf : IsIso ((QhC).map ((P).map f))) : QuasiIso f := by
  letI : IsIso ((QhC).map ((P).map f)) := hf
  constructor
  intro i
  apply (quasiIsoAt_iff_isIso_homologyMap f i).2
  rw [homologyMap_eq_quotient_conjugate f i]
  infer_instance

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
  have h₁ : IsIso t.hom₁ := by
    change IsIso ((QhC).map ((P).map a))
    exact isIso_quotient_map_of_quasiIso a ha
  have h₂ : IsIso t.hom₂ := by
    change IsIso ((QhC).map ((P).map b))
    exact isIso_quotient_map_of_quasiIso b hb
  have h₃ := isIso₃_of_isIso₁₂ t hT hT' h₁ h₂
  apply quasiIso_of_isIso_quotient_map (mappingCone.map f g a b h)
  change IsIso ((QhC).map ((P).map (mappingCone.map f g a b h))) at h₃
  exact h₃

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
    hprev.of_iso (quotientHomologyIso (mappingCone f) (i - 1))
  have hcurr' : IsZero ((DerivedCategory.homologyFunctor C i).obj T.obj₃) :=
    hcurr.of_iso (quotientHomologyIso (mappingCone f) i)
  letI : Epi ((DerivedCategory.homologyFunctor C i).map T.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT i).2
      (hcurr'.eq_of_tgt _ _)
  letI : Mono ((DerivedCategory.homologyFunctor C i).map T.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i
      (by omega)).2 (hprev'.eq_of_src _ _)
  have hi : IsIso ((DerivedCategory.homologyFunctor C i).map ((QhC).map ((P).map f))) := by
    change IsIso ((DerivedCategory.homologyFunctor C i).map T.mor₁)
    exact isIso_of_mono_of_epi _
  let H := DerivedCategory.homologyFunctor C i
  letI : IsIso (H.map T.mor₁) := by
    change IsIso ((DerivedCategory.homologyFunctor C i).map ((QhC).map ((P).map f)))
    exact hi
  let eK : H.obj T.obj₁ ≅ K.homology i := quotientHomologyIso K i
  let eL : H.obj T.obj₂ ≅ L.homology i := quotientHomologyIso L i
  have hEq : HomologicalComplex.homologyMap f i =
      eK.inv ≫ H.map T.mor₁ ≫ eL.hom :=
    homologyMap_eq_quotient_conjugate f i
  rw [hEq]
  infer_instance

/-- The complementary native adjacent criterion controls the original cone
homology from an epimorphism and the following monomorphism. -/
lemma isZero_mappingCone_homology_of_epi_mono
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (i : ℤ)
    (he : Epi (HomologicalComplex.homologyMap f i))
    (hm : Mono (HomologicalComplex.homologyMap f (i + 1))) :
    IsZero ((mappingCone f).homology i) := by
  let T := derivedConeTriangle f
  have hT : T ∈ distTriang (DerivedCategory C) := derivedConeTriangle_distinguished f
  letI : Epi (HomologicalComplex.homologyMap f i) := he
  letI : Mono (HomologicalComplex.homologyMap f (i + 1)) := hm
  have he' : Epi ((DerivedCategory.homologyFunctor C i).map T.mor₁) := by
    change Epi ((DerivedCategory.homologyFunctor C i).map ((QhC).map ((P).map f)))
    rw [quotientHomologyMap_eq_conjugate f i]
    infer_instance
  have hm' : Mono ((DerivedCategory.homologyFunctor C (i + 1)).map T.mor₁) := by
    change Mono ((DerivedCategory.homologyFunctor C (i + 1)).map ((QhC).map ((P).map f)))
    rw [quotientHomologyMap_eq_conjugate f (i + 1)]
    infer_instance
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
  exact hz.of_iso (quotientHomologyIso (mappingCone f) i).symm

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
    hcone.of_iso (quotientHomologyIso (CochainComplex.mappingCone f) i)
  have hm : H.map T.mor₂ = 0 := hz.eq_of_tgt _ _
  letI : Epi (H.map T.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT i).mpr hm
  let eK : H.obj T.obj₁ ≅ K.homology i := quotientHomologyIso K i
  let eL : H.obj T.obj₂ ≅ L.homology i := quotientHomologyIso L i
  have hEq : HomologicalComplex.homologyMap f i =
      eK.inv ≫ H.map T.mor₁ ≫ eL.hom :=
    homologyMap_eq_quotient_conjugate f i
  constructor
  intro Z g h hgh
  apply (cancel_epi eL.hom).1
  apply (cancel_epi (H.map T.mor₁)).1
  have hc := congrArg (fun z => eK.hom ≫ z) hgh
  simpa only [hEq, Category.assoc, Iso.hom_inv_id_assoc] using hc

/-- Zero previous cone homology earns monomorphy of the original homology map. -/
theorem mono_homologyMap_of_isZero_previous_mappingCone
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (i : ℤ)
    (hcone : IsZero ((CochainComplex.mappingCone f).homology (i - 1))) :
    Mono (HomologicalComplex.homologyMap f i) := by
  let T := derivedConeTriangle f
  have hT : T ∈ distTriang (DerivedCategory C) := derivedConeTriangle_distinguished f
  let H := DerivedCategory.homologyFunctor C (i - 1)
  have hz : IsZero (H.obj T.obj₃) :=
    hcone.of_iso (quotientHomologyIso (CochainComplex.mappingCone f) (i - 1))
  have hδ : DerivedCategory.HomologySequence.δ T (i - 1) i (by omega) = 0 :=
    hz.eq_of_src _ _
  letI : Mono ((DerivedCategory.homologyFunctor C i).map T.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff
      T hT (i - 1) i (by omega)).mpr hδ
  let H₁ := DerivedCategory.homologyFunctor C i
  let eK : H₁.obj T.obj₁ ≅ K.homology i := quotientHomologyIso K i
  let eL : H₁.obj T.obj₂ ≅ L.homology i := quotientHomologyIso L i
  have hEq : HomologicalComplex.homologyMap f i =
      eK.inv ≫ H₁.map T.mor₁ ≫ eL.hom :=
    homologyMap_eq_quotient_conjugate f i
  constructor
  intro Z g h hgh
  apply (cancel_mono eK.inv).1
  apply (cancel_mono (H₁.map T.mor₁)).1
  have hc := congrArg (fun z => z ≫ eL.inv) hgh
  simpa only [hEq, Category.assoc, Iso.hom_inv_id, Category.comp_id] using hc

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
