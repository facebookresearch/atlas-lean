/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.CofibrantDGModuleScalarExtension
import Batteries.Tactic.Lint

open CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels

universe u

variable {k : Type u} [CommRing k] {C D : DGCat k} (f : C ⟶ D) (R : RestrictionModel f)

-- The identity transposes to the specified unit.
example (M : DGDerivedModules k C) :
    let L := cofibrant_dg_module_scalar_extension k C D f R
    ((L.homIso M (L.functor.obj M).obj).hom.f 0) (dgId k (L.functor.obj M).obj) = L.unit M := by
  intro L
  rw [L.hom_formula, EnrichedFunctor.dgMap_dgId, dgComp_dgId]

-- A homogeneous map to a restricted raw target extends uniquely, without a cycle hypothesis.
example (M : DGDerivedModules k C) (N : RightModule k D) (n : ℤ)
    (a : DGHom k n M.obj (R.functor.obj N)) :
    let L := cofibrant_dg_module_scalar_extension k C D f R
    ∃! b : DGHom k n (L.functor.obj M).obj N,
      dgComp k (L.unit M) (R.functor.dgMap n b) (zero_add n) = a := by
  intro L
  let e := HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ) n
  have h := ConcreteCategory.bijective_of_isIso (e.mapIso (L.homIso M N)).hom
  obtain ⟨b, hb⟩ := h.2 a
  exact ⟨b, (L.hom_formula M N n b).symm.trans hb,
    fun c hc => h.1 (((L.hom_formula M N n c).trans hc).trans hb.symm)⟩

#print axioms cofibrant_dg_module_scalar_extension
#lint only unusedArguments in MathlibExt.CategoryTheory.CofibrantDGModuleScalarExtension
