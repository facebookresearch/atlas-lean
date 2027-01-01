/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.StructuralCohomologicalAmplitude
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# The actual finite-window cospan

The lower map is induced by K → τ≥a K. The upper map is induced by
τ≤b(τ≥a K) → τ≥a K. These are native maps before any amplitude bound
is imposed, and are natural in K and arbitrary transformations of T.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC wC uD vD wD

namespace DerivedCategory.FiniteWindow

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]

/-- The native finite-window functor, with lower truncation first. -/
abbrev window (a b : ℤ) : DerivedCategory C ⥤ DerivedCategory C := TStructure.t.truncLEGE a b

variable (T : DerivedCategory C ⥤ DerivedCategory D) (n a b : ℤ) (K : DerivedCategory C)

/-- The actual lower projection on cohomology. -/
def lowerMap : (homologyFunctor D n).obj (T.obj K) ⟶
    (homologyFunctor D n).obj (T.obj ((TStructure.t.truncGE a).obj K)) :=
  (homologyFunctor D n).map (T.map ((TStructure.t.truncGEπ a).app K))

/-- The actual upper inclusion on cohomology, with the same intermediate object. -/
def upperMap : (homologyFunctor D n).obj (T.obj ((window a b).obj K)) ⟶
    (homologyFunctor D n).obj (T.obj ((TStructure.t.truncGE a).obj K)) :=
  (homologyFunctor D n).map
    (T.map ((TStructure.t.truncLEι b).app ((TStructure.t.truncGE a).obj K)))

variable (L : DerivedCategory C) (f : K ⟶ L)

@[reassoc]
theorem lowerMap_naturality : (homologyFunctor D n).map (T.map f) ≫ lowerMap T n a L =
    lowerMap T n a K ≫ (homologyFunctor D n).map (T.map ((TStructure.t.truncGE a).map f)) := by
  let F := T ⋙ homologyFunctor D n
  let τ : DerivedCategory C ⥤ DerivedCategory C := TStructure.t.truncGE a
  let π : 𝟭 (DerivedCategory C) ⟶ τ := TStructure.t.truncGEπ a
  have h := π.naturality f
  change f ≫ π.app L = π.app K ≫ τ.map f at h
  change F.map f ≫ F.map (π.app L) = F.map (π.app K) ≫ F.map (τ.map f)
  exact ((F.map_comp f (π.app L)).symm.trans (F.congr_map h)).trans
    (F.map_comp (π.app K) (τ.map f))

@[reassoc]
theorem upperMap_naturality :
    (homologyFunctor D n).map (T.map ((window a b).map f)) ≫ upperMap T n a b L =
      upperMap T n a b K ≫ (homologyFunctor D n).map (T.map ((TStructure.t.truncGE a).map f)) := by
  let F := T ⋙ homologyFunctor D n
  let τ : DerivedCategory C ⥤ DerivedCategory C := TStructure.t.truncGE a
  let ι : TStructure.t.truncLE b ⟶ 𝟭 (DerivedCategory C) := TStructure.t.truncLEι b
  have h := ι.naturality (τ.map f)
  change (window a b).map f ≫ ι.app (τ.obj L) = ι.app (τ.obj K) ≫ τ.map f at h
  change F.map ((window a b).map f) ≫ F.map (ι.app (τ.obj L)) =
    F.map (ι.app (τ.obj K)) ≫ F.map (τ.map f)
  exact ((F.map_comp ((window a b).map f) (ι.app (τ.obj L))).symm.trans (F.congr_map h)).trans
    (F.map_comp (ι.app (τ.obj K)) (τ.map f))

variable (U : DerivedCategory C ⥤ DerivedCategory D) (α : T ⟶ U)

/-- No invertibility of the transformation is needed for the lower cospan square. -/
@[reassoc]
theorem lowerMap_transformation :
    (homologyFunctor D n).map (α.app K) ≫ lowerMap U n a K =
      lowerMap T n a K ≫
        (homologyFunctor D n).map (α.app ((TStructure.t.truncGE a).obj K)) := by
  rw [lowerMap, lowerMap, ← Functor.map_comp, ← α.naturality, Functor.map_comp]

/-- The upper cospan square also holds for a noninvertible transformation. -/
@[reassoc]
theorem upperMap_transformation :
    (homologyFunctor D n).map (α.app ((window a b).obj K)) ≫ upperMap U n a b K =
      upperMap T n a b K ≫
        (homologyFunctor D n).map (α.app ((TStructure.t.truncGE a).obj K)) := by
  rw [upperMap, upperMap, ← Functor.map_comp, ← α.naturality, Functor.map_comp]

end DerivedCategory.FiniteWindow
