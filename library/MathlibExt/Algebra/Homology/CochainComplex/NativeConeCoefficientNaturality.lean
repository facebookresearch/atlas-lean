/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSquareCoefficientComparison

/-!
# Actual coefficient transformations of the native cone comparison

An arbitrary natural transformation between additive coefficient functors
gives an actual strict square between the mapped cochain maps. The native
cone map of that square commutes with the original additive comparisons.
The transformation need not be monic, epic, invertible or linear over an
additional scalar ring. The resulting square is proved, never input data.

Source: derived here.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex.NativeConeSquare

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  (τ : F ⟶ G) {I J : CochainComplex C ℤ}

/-- **The native cone comparison is natural in an arbitrary actual coefficient.**

For the original cochain map `φ`, let `N = τ_*` be the native transformation
on cochain complexes. Its actual naturality supplies the two mapped endpoint
maps and their strict square. The original mapped cone comparison followed
by this native cone map equals `N` at the original cone followed by the target
comparison. No exactness, faithful reader or coefficient-Iso premise is used.

Source: derived here. -/
@[reassoc]
theorem coefficient_transformation_square (φ : I ⟶ J) :
    let N := τ.mapHomologicalComplex (.up ℤ)
    N.app (mappingCone φ) ≫ (mappingCone.mapHomologicalComplexIso φ G).hom =
      (mappingCone.mapHomologicalComplexIso φ F).hom ≫
        mappingCone.map ((F.mapHomologicalComplex (.up ℤ)).map φ)
          ((G.mapHomologicalComplex (.up ℤ)).map φ) (N.app I) (N.app J)
          (N.naturality φ) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let H' := G.mapHomologicalComplex (.up ℤ)
  let N := τ.mapHomologicalComplex (.up ℤ)
  let m := mappingCone.map (H.map φ) (H'.map φ) (N.app I) (N.app J) (N.naturality φ)
  change N.app (mappingCone φ) ≫ (mappingCone.mapHomologicalComplexIso φ G).hom =
    (mappingCone.mapHomologicalComplexIso φ F).hom ≫ m
  ext q
  change τ.app ((mappingCone φ).X q) ≫
      (mappingCone.mapHomologicalComplexIso φ G).hom.f q =
    (mappingCone.mapHomologicalComplexIso φ F).hom.f q ≫ m.f q
  apply (mappingCone.ext_to_iff (φ := H'.map φ) q (q + 1) rfl _ _).2
  constructor
  · calc
      _ = τ.app ((mappingCone φ).X q) ≫
          G.map ((mappingCone.fst φ).1.v q (q + 1) rfl) := by
        rw [Category.assoc, additiveConeComparison_fst_component]
      _ = F.map ((mappingCone.fst φ).1.v q (q + 1) rfl) ≫ τ.app (I.X (q + 1)) :=
        (τ.naturality _).symm
      _ = ((mappingCone.mapHomologicalComplexIso φ F).hom.f q ≫ m.f q) ≫
          (mappingCone.fst (H'.map φ)).1.v q (q + 1) rfl := by
        symm
        dsimp only [m]
        rw [Category.assoc, square_fst, ← Category.assoc,
          additiveConeComparison_fst_component]
  · calc
      _ = τ.app ((mappingCone φ).X q) ≫
          G.map ((mappingCone.snd φ).v q q (add_zero q)) := by
        rw [Category.assoc, additiveConeComparison_snd_component]
      _ = F.map ((mappingCone.snd φ).v q q (add_zero q)) ≫ τ.app (J.X q) :=
        (τ.naturality _).symm
      _ = ((mappingCone.mapHomologicalComplexIso φ F).hom.f q ≫ m.f q) ≫
          (mappingCone.snd (H'.map φ)).v q q (add_zero q) := by
        symm
        dsimp only [m]
        rw [Category.assoc, square_snd, ← Category.assoc,
          additiveConeComparison_snd_component]

/-- **The inverse native comparison retains the same actual coefficient.**

Use the same original `φ,τ`. The native cone map of the coefficient square
followed by the inverse target comparison equals the inverse source comparison
followed by the actual coefficient at the original cone. Both comparisons
are the existing native Isos, not selected outcomes.

Source: derived here. -/
@[reassoc]
theorem coefficient_transformation_inverse (φ : I ⟶ J) :
    let N := τ.mapHomologicalComplex (.up ℤ)
    mappingCone.map ((F.mapHomologicalComplex (.up ℤ)).map φ)
        ((G.mapHomologicalComplex (.up ℤ)).map φ) (N.app I) (N.app J)
        (N.naturality φ) ≫ (mappingCone.mapHomologicalComplexIso φ G).inv =
      (mappingCone.mapHomologicalComplexIso φ F).inv ≫ N.app (mappingCone φ) := by
  let N := τ.mapHomologicalComplex (.up ℤ)
  apply (cancel_epi (mappingCone.mapHomologicalComplexIso φ F).hom).1
  rw [← Category.assoc, ← coefficient_transformation_square F G τ φ,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end CochainComplex.NativeConeSquare
