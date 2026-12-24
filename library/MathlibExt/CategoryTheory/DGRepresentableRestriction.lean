/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGBimodulePushforwardModels

/-!
# Restriction of representable DG modules

For a DG functor `f : A ⟶ B` over a field, the map from the representable at `(y, x)` to the
restriction of the representable at `(f y, f x)` has components given by the tensor product
of the two maps on Hom complexes, with the first variable in the opposite category.
-/

open CategoryTheory Opposite CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels

universe u

section

variable {k : Type u} [CommRing k] {C D : DGCat k} (F : C ⟶ D) (X : C)

private noncomputable def restrictRepresentable :
    (dgYoneda k).obj X ⟶ restrictModule F ((dgYoneda k).obj (F.obj X)) :=
  (dgYonedaEquiv X (restrictModule F ((dgYoneda k).obj (F.obj X))).toEnrichedFunctor).symm
    ⟨dgId k (F.obj X), LinearMap.mem_ker.mpr (dgDifferential_dgId k _)⟩

private theorem restrictRepresentable_component (Y : C) :
    moduleComponent (restrictRepresentable F X) (op Y) = F.map Y X := by
  ext1 r
  refine ModuleCat.hom_ext (LinearMap.ext fun (g : DGHom k r Y X) ↦ ?_)
  let M := (restrictModule F ((dgYoneda k).obj (F.obj X))).toEnrichedFunctor
  refine (dgApp_dgYonedaEquiv_symm_v X M
    ⟨dgId k (F.obj X), LinearMap.mem_ker.mpr (dgDifferential_dgId k _)⟩ g).trans ?_
  change ((M.dgMap r (X := op X) (Y := op Y) g : Cochain _ _ r).v 0 r (zero_add r)).hom
    (dgId k (F.obj X)) = ((F.map Y X).f r).hom g
  erw [EnrichedFunctor.comp_dgMap (EnrichedFunctor.op (V := Cochains k) F)
    (dgRepresentable k (F.obj X)), EnrichedFunctor.op_dgMap, dgRepresentable_dgMap,
    dgPrecomp_v, dgComp_dgId, EnrichedFunctor.dgMap_apply]

end

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

/-- Restriction of the actual representable uses both native DG Hom-factor maps. -/
@[nolint defsWithUnderscore]
public noncomputable def dg_representable_restriction (k : Type u) [Field k] (A B : DGCat k)
    (f : A ⟶ B) (T : EnvelopingMap f) (R : RestrictionModel T.functor) (x : A) (y : Aᵒᵖ) :
    RepresentableRestrictionMapModel f T R x y := by
  let X : enveloping A A := (op y.unop, x)
  let N := (dgYoneda k (C := enveloping B B)).obj (op (f.obj y.unop), f.obj x)
  have e : restrictModule T.functor ((dgYoneda k).obj (T.functor.obj X)) = R.functor.obj N := by
    erw [R.object_eq N, T.object_eq X]
    rfl
  refine ⟨restrictRepresentable T.functor X ≫ eqToHom e, ?_⟩
  intro z w r
  erw [← HomologicalComplex.comp_f, moduleComponent_comp, Category.assoc]
  have he := eqToHom_map (moduleEvaluationFunctor (k := k) (moduleIndex A A z w)) e
  change moduleComponent (eqToHom e) (moduleIndex A A z w) = _ at he
  unfold restrictionValueIso moduleIndex
  erw [he, eqToIso.hom, eqToHom_trans, restrictRepresentable_component T.functor X (op z, w.unop)]
  exact congrArg (fun g ↦ g.f r) (T.map_eq (op z, w.unop) X)

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
