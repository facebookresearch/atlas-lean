/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModelContracts
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Restricting a quasi-isomorphism along homotopy splittings

For cochain complexes over a commutative ring, suppose that the source projection
splits up to homotopy and the target projection splits strictly. If a quasi-isomorphism
commutes with the projections via a given map of summands and intertwines the projectors
up to homotopy, then on homology the map of summands is a retract of the full comparison.
-/

public section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

open _root_.CategoryTheory HomologicalComplex
open MathlibExt.CategoryTheory.DGModelContracts

universe u
variable {k : Type u} [CommRing k] {X Y Z W : Cochains k}

/-- For cochain complexes over a commutative ring, suppose the source projection has a section
up to homotopy and the target projection has a strict section. If a quasi-isomorphism commutes
with the projections via a given cochain map and intertwines the projectors up to homotopy,
that cochain map is a quasi-isomorphism by `MorphismProperty.of_retract` on homology. -/
theorem quasiIso_of_splittings (a : X ⟶ Y) (b : Y ⟶ X) (j : W ⟶ Z) (w : Z ⟶ W)
    (t : Y ⟶ Z) (g : X ⟶ W) (ht : QuasiIso t)
    (hab : Homotopy (a ≫ b) (𝟙 X)) (hjw : j ≫ w = 𝟙 W)
    (hproj : Homotopy ((b ≫ a) ≫ t) (t ≫ w ≫ j)) (hg : b ≫ g = t ≫ w) :
    QuasiIso g := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hs := hab.homologyMap_eq i
  have hp := hproj.homologyMap_eq i
  have hr := congrArg (fun f => homologyMap f i) hg
  have hw := congrArg (fun f => homologyMap f i) hjw
  simp only [homologyMap_comp, homologyMap_id] at hs hp hr hw
  have hi : homologyMap a i ≫ homologyMap t i = homologyMap g i ≫ homologyMap j i := by
    rw [← Category.assoc, ← hr, Category.assoc] at hp
    rw [← Category.id_comp (homologyMap g i), ← hs, Category.assoc, Category.assoc,
      ← Category.assoc (homologyMap b i), ← hp, ← Category.assoc, ← Category.assoc, hs,
      Category.id_comp]
  have h : RetractArrow (homologyMap g i) (homologyMap t i) :=
    { i := Arrow.homMk (homologyMap a i) (homologyMap j i) hi
      r := Arrow.homMk (homologyMap b i) (homologyMap w i) hr
      retract := by ext <;> simp [hs, hw] }
  exact MorphismProperty.of_retract (P := MorphismProperty.isomorphisms _) h
    (show IsIso (homologyMap t i) from inferInstance)

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
