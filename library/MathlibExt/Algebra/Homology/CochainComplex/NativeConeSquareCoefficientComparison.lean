/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSquareCoordinates
public import MathlibExt.Algebra.Homology.KInjective.AdditiveConeComponents

/-!
# Actual additive cone comparison under strict source squares

The native additive comparison between the image of a cone and the cone of
the mapped comparison is natural for an actual strict source square. Its
first and second component readers give the proof, retaining both original
endpoint maps. There is no separate comparison or cone functor construction.

Only additivity is required of the coefficient functor. All category worlds
remain independent. The result does not say that the coefficient preserves
original homology, kernels or quasi-isomorphisms.

Source: derived here from the native comparison and its component formulas.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex.NativeConeSquare

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]
  (F : C ⥤ D) [F.Additive]
  {I J I' J' : CochainComplex C ℤ}

/-- **The actual native additive cone comparison retains a strict source square.**

Supply `φ : I → J`, `ψ : I' → J'`, actual endpoint maps `a,b` and the original
square `φ;b = a;ψ`. Let `H = F_*` be the native functor on cochain complexes.
Mapping the original cone map and then using the target comparison equals
using the source comparison and the native cone map of the actual mapped
square. No comparison square, exactness or isomorphism of `a,b` is assumed.

Source: derived here. -/
@[reassoc]
theorem coefficient_source_square
    (φ : I ⟶ J) (ψ : I' ⟶ J') (a : I ⟶ I') (b : J ⟶ J')
    (h : φ ≫ b = a ≫ ψ) :
    let H := F.mapHomologicalComplex (.up ℤ)
    H.map (mappingCone.map φ ψ a b h) ≫
        (mappingCone.mapHomologicalComplexIso ψ F).hom =
      (mappingCone.mapHomologicalComplexIso φ F).hom ≫
        mappingCone.map (H.map φ) (H.map ψ) (H.map a) (H.map b)
          (by rw [← H.map_comp, h, H.map_comp]) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let m := mappingCone.map φ ψ a b h
  let m' := mappingCone.map (H.map φ) (H.map ψ) (H.map a) (H.map b)
    (by rw [← H.map_comp, h, H.map_comp])
  change H.map m ≫ (mappingCone.mapHomologicalComplexIso ψ F).hom =
    (mappingCone.mapHomologicalComplexIso φ F).hom ≫ m'
  ext q
  change F.map (m.f q) ≫ (mappingCone.mapHomologicalComplexIso ψ F).hom.f q =
    (mappingCone.mapHomologicalComplexIso φ F).hom.f q ≫ m'.f q
  apply (mappingCone.ext_to_iff (φ := H.map ψ) q (q + 1) rfl _ _).2
  constructor
  · calc
      _ = F.map (m.f q) ≫ F.map ((mappingCone.fst ψ).1.v q (q + 1) rfl) := by
        rw [Category.assoc, additiveConeComparison_fst_component]
      _ = F.map (m.f q ≫ (mappingCone.fst ψ).1.v q (q + 1) rfl) :=
        (F.map_comp _ _).symm
      _ = F.map ((mappingCone.fst φ).1.v q (q + 1) rfl ≫ a.f (q + 1)) := by
        dsimp only [m]
        rw [square_fst]
      _ = F.map ((mappingCone.fst φ).1.v q (q + 1) rfl) ≫ F.map (a.f (q + 1)) :=
        F.map_comp _ _
      _ = ((mappingCone.mapHomologicalComplexIso φ F).hom.f q ≫ m'.f q) ≫
          (mappingCone.fst (H.map ψ)).1.v q (q + 1) rfl := by
        symm
        dsimp only [m']
        rw [Category.assoc, square_fst, ← Category.assoc,
          additiveConeComparison_fst_component]
  · calc
      _ = F.map (m.f q) ≫ F.map ((mappingCone.snd ψ).v q q (add_zero q)) := by
        rw [Category.assoc, additiveConeComparison_snd_component]
      _ = F.map (m.f q ≫ (mappingCone.snd ψ).v q q (add_zero q)) :=
        (F.map_comp _ _).symm
      _ = F.map ((mappingCone.snd φ).v q q (add_zero q) ≫ b.f q) := by
        dsimp only [m]
        rw [square_snd]
      _ = F.map ((mappingCone.snd φ).v q q (add_zero q)) ≫ F.map (b.f q) :=
        F.map_comp _ _
      _ = ((mappingCone.mapHomologicalComplexIso φ F).hom.f q ≫ m'.f q) ≫
          (mappingCone.snd (H.map ψ)).v q q (add_zero q) := by
        symm
        dsimp only [m']
        rw [Category.assoc, square_snd, ← Category.assoc,
          additiveConeComparison_snd_component]

/-- **An actual morphism of arrows has the same coefficient-comparison square.**

For the native `Arrow` morphism `u`, its actual `left,right,w` data supply the
strict square. The original native comparison equation therefore applies
without a new Arrow functor, model choice or transported-square premise.

Source: derived here. -/
@[reassoc]
theorem coefficient_arrow_square
    (φ : I ⟶ J) (ψ : I' ⟶ J') (u : Arrow.mk φ ⟶ Arrow.mk ψ) :
    let H := F.mapHomologicalComplex (.up ℤ)
    H.map (mappingCone.map φ ψ u.left u.right u.w.symm) ≫
        (mappingCone.mapHomologicalComplexIso ψ F).hom =
      (mappingCone.mapHomologicalComplexIso φ F).hom ≫
        mappingCone.map (H.map φ) (H.map ψ) (H.map u.left) (H.map u.right)
          (by rw [← H.map_comp, u.w.symm, H.map_comp]) := by
  exact coefficient_source_square F φ ψ u.left u.right u.w.symm

end CochainComplex.NativeConeSquare
