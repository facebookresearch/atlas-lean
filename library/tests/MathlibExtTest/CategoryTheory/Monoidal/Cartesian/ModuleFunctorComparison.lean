/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFunctorComparison
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
Consumer checks for comparisons of transported internal modules: additivity of transport, the
semilinear carrier comparison induced by a natural transformation between strong monoidal
functors, its nonidentity components between precomposition functors, and the forward and
inverse carriers of the comparison induced by a natural isomorphism.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj RingObj ModObj ModuleObj CategoryTheory.Obj

universe w v₁ v₂ u₁ u₂

namespace ModuleFunctorComparisonTest

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  (R : RingObjCat C) {M N : ModuleObjCat R.X}

example (F : C ⥤ D) [F.Monoidal] : (F.mapModuleObj R).Additive :=
  Functor.mapModuleObj_additive F R

example (F : C ⥤ D) [F.Monoidal] (f g : M ⟶ N) :
    (F.mapModuleObj R).map (f + g) = (F.mapModuleObj R).map f + (F.mapModuleObj R).map g :=
  (F.mapModuleObj R).map_add

example {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (α : F ⟶ G) (M : ModuleObjCat R.X) :
    ((Functor.mapModuleObjNatTrans α R).app M).hom = α.app M.X := rfl

/-- The carrier comparison has the semilinearity diagram for the two original tensor
comparisons, without assuming the natural transformation separately monoidal. -/
example {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (α : F ⟶ G) (M : ModuleObjCat R.X) :
    γ[(F.mapRingObj.obj R).X, ((F.mapModuleObj R).obj M).X] ≫ α.app M.X =
      (α.app R.X ⊗ₘ α.app M.X) ≫
        γ[(G.mapRingObj.obj R).X, ((G.mapModuleObj R).obj M).X] := by
  have h := IsModHom.smul_hom (A := (F.mapRingObj.obj R).X)
    (f := ((Functor.mapModuleObjNatTrans α R).app M).hom)
  change (Functor.LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X]) ≫ α.app M.X =
    (F.obj R.X ◁ α.app M.X) ≫ (α.app R.X ▷ G.obj M.X) ≫
      Functor.LaxMonoidal.μ G R.X M.X ≫ G.map γ[R.X, M.X] at h
  rw [tensorHom_def', Category.assoc]
  exact h

example {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (e : F ≅ G) (M : ModuleObjCat R.X) :
    ((Functor.mapModuleObjNatIso e R).hom.app M).hom = e.hom.app M.X ∧
      ((Functor.mapModuleObjNatIso e R).inv.app M).hom = e.inv.app M.X :=
  ⟨Functor.mapModuleObjNatIso_hom_app_hom e R M, Functor.mapModuleObjNatIso_inv_app_hom e R M⟩

section Precomposition

variable {J K : Type*} [Category J] [Category K] {Φ Ψ : J ⥤ K} (τ : Φ ⟶ Ψ)

/-- Between precomposition functors, the module comparison induced by `τ : Φ ⟶ Ψ` has the
nonidentity component `P.X.map (τ.app j)` at `j`, semilinear along `S.X.map (τ.app j)`. -/
example (S : RingObjCat (K ⥤ Type w)) (P : ModuleObjCat S.X) (j : J) (x : P.X.obj (Φ.obj j)) :
    ((Functor.mapModuleObjNatTrans ((Functor.whiskeringLeft J K (Type w)).map τ) S).app
      P).hom.app j x = P.X.map (τ.app j) x := rfl

end Precomposition

end ModuleFunctorComparisonTest
