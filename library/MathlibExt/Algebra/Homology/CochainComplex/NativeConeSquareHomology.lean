/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeCoefficientComposition
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Native homology readout of actual coefficient cone squares

Apply the native homology functor to the actual cone-comparison equations.
The comparison is already a chain isomorphism, so all degrees of homology
of the image complex are transported. No statement that an arbitrary
additive coefficient preserves original homology or quasi-isomorphisms
is introduced. The pointwise criterion compares two actual maps in `D`.

Source: derived here from native homology functoriality.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex.NativeConeSquare

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]
  [CategoryWithHomology D]
  (F : C ⥤ D) [F.Additive] {I J I' J' : CochainComplex C ℤ}

/-- **Every degree reads the actual strict coefficient square on native homology.**

For an original strict square `φ;b = a;ψ` and arbitrary integer `n`, apply
native `homologyMap` to the coefficient-comparison equation. Its objects
are homology of the actual image cones and cones of the actual image maps.
No original-to-image homology comparison or exactness of `F` is assumed.

Source: actual coefficient source square and native homology composition. -/
@[reassoc]
theorem coefficient_source_homology
    (φ : I ⟶ J) (ψ : I' ⟶ J') (a : I ⟶ I') (b : J ⟶ J')
    (h : φ ≫ b = a ≫ ψ) (n : ℤ) :
    let H := F.mapHomologicalComplex (.up ℤ)
    homologyMap (H.map (mappingCone.map φ ψ a b h)) n ≫
        homologyMap (mappingCone.mapHomologicalComplexIso ψ F).hom n =
      homologyMap (mappingCone.mapHomologicalComplexIso φ F).hom n ≫
        homologyMap (mappingCone.map (H.map φ) (H.map ψ) (H.map a) (H.map b)
          (by rw [← H.map_comp, h, H.map_comp])) n := by
  simpa only [homologyMap_comp] using congrArg (fun f => homologyMap f n)
    (coefficient_source_square F φ ψ a b h)

/-- **The original native cone comparison has invertible homology in every degree.**

For the actual cochain map `φ` and any integer `n`, the existing additive
cone comparison is a chain Iso, and native homology sends its hom to an
isomorphism. This says nothing about `F` of original homology.

Source: native homology of an actual chain Iso. -/
theorem coefficient_comparison_homology_isIso (φ : I ⟶ J) (n : ℤ) :
    IsIso (homologyMap (mappingCone.mapHomologicalComplexIso φ F).hom n) := by
  infer_instance

/-- **The two actual image-square maps have the same sharp native degree criterion.**

For the same strict original square and arbitrary integer `n`, the image of
the original cone map is `QuasiIsoAt n` exactly when the cone map of the
actual mapped square is `QuasiIsoAt n`. The two native comparison Isos earn
this conjugation. No preservation of the original cone map's homology is input.

Source: the actual homology square and native Iso cancellation. -/
theorem coefficient_source_quasiIsoAt_iff
    (φ : I ⟶ J) (ψ : I' ⟶ J') (a : I ⟶ I') (b : J ⟶ J')
    (h : φ ≫ b = a ≫ ψ) (n : ℤ) :
    let H := F.mapHomologicalComplex (.up ℤ)
    QuasiIsoAt (H.map (mappingCone.map φ ψ a b h)) n ↔
      QuasiIsoAt (mappingCone.map (H.map φ) (H.map ψ) (H.map a) (H.map b)
        (by rw [← H.map_comp, h, H.map_comp])) n := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let s := (homologyFunctor D (.up ℤ) n).mapIso
    (mappingCone.mapHomologicalComplexIso φ F)
  let t := (homologyFunctor D (.up ℤ) n).mapIso
    (mappingCone.mapHomologicalComplexIso ψ F)
  let x := homologyMap (H.map (mappingCone.map φ ψ a b h)) n
  let y := homologyMap (mappingCone.map (H.map φ) (H.map ψ) (H.map a) (H.map b)
    (by rw [← H.map_comp, h, H.map_comp])) n
  have hxyt : x ≫ t.hom = s.hom ≫ y := coefficient_source_homology F φ ψ a b h n
  have hy : y = s.inv ≫ x ≫ t.hom := by
    apply (cancel_epi s.hom).1
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hxyt.symm
  have hx : x = s.hom ≫ y ≫ t.inv := by
    apply (cancel_mono t.hom).1
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hxyt
  rw [quasiIsoAt_iff_isIso_homologyMap, quasiIsoAt_iff_isIso_homologyMap]
  change IsIso x ↔ IsIso y
  constructor
  · intro hI
    letI := hI
    rw [hy]
    infer_instance
  · intro hI
    letI := hI
    rw [hx]
    infer_instance

/-- **The full native criteria agree for the two actual image-square cone maps.**

For the original square, apply the preceding equivalence at every integer
degree. This is a comparison inside the image category, with no assertion
that an arbitrary additive `F` preserves the original map's quasi-isomorphism.

Source: native `quasiIso_iff` and the pointwise actual-map criterion. -/
theorem coefficient_source_quasiIso_iff
    (φ : I ⟶ J) (ψ : I' ⟶ J') (a : I ⟶ I') (b : J ⟶ J')
    (h : φ ≫ b = a ≫ ψ) :
    let H := F.mapHomologicalComplex (.up ℤ)
    QuasiIso (H.map (mappingCone.map φ ψ a b h)) ↔
      QuasiIso (mappingCone.map (H.map φ) (H.map ψ) (H.map a) (H.map b)
        (by rw [← H.map_comp, h, H.map_comp])) := by
  simp only [quasiIso_iff, coefficient_source_quasiIsoAt_iff]

/-- **Arbitrary actual coefficients retain the homology comparison square.**

For additive `F,G`, arbitrary `τ : F ⇒ G`, the original cochain map `φ` and
every integer `n`, the native homology maps retain the actual coefficient
cone square. The coefficient can be noninvertible and neither functor is
assumed exact or faithful.

Source: the actual coefficient transformation square and homology functoriality. -/
@[reassoc]
theorem coefficient_transformation_homology (G : C ⥤ D) [G.Additive]
    (τ : F ⟶ G) (φ : I ⟶ J) (n : ℤ) :
    let N := τ.mapHomologicalComplex (.up ℤ)
    homologyMap (N.app (mappingCone φ)) n ≫
        homologyMap (mappingCone.mapHomologicalComplexIso φ G).hom n =
      homologyMap (mappingCone.mapHomologicalComplexIso φ F).hom n ≫
        homologyMap (mappingCone.map ((F.mapHomologicalComplex (.up ℤ)).map φ)
          ((G.mapHomologicalComplex (.up ℤ)).map φ) (N.app I) (N.app J)
          (N.naturality φ)) n := by
  simpa only [homologyMap_comp] using congrArg (fun f => homologyMap f n)
    (coefficient_transformation_square F G τ φ)

end CochainComplex.NativeConeSquare
