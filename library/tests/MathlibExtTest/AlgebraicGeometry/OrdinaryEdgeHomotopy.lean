/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.OrdinaryEdgeHomotopy

open CategoryTheory AlgebraicGeometry
open MathlibExt.DGSource DGHomotopyCategory
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedGlobalSectionBaseChange

universe u

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {A : CommAlgCat.{u} k}
  {C : OrdinaryCoefficientSource N A} (V : OrdinaryModuleSource C)
  {O : ∀ X : Scheme.{u}, EtaleStructureSource X}
  (J : AffineEtaleModuleSource O (ordinaryRing A))
  {M M' : RightModule k (coefficientCategory N (ordinaryAlgebras.obj A))}

attribute [local instance] HasDerivedCategory.standard

example : (V.etaleRealization J).obj (of k M) = associatedEtaleDerived J (V.functor.obj M) :=
  V.etaleRealization_obj J M

example (a b : DGHom k 0 M M') (ha : dgDifferential k 0 a = 0) (hb : dgDifferential k 0 b = 0)
    (h : a - b ∈ dgBoundaries k M M') :
    DerivedCategory.Q.map ((J.functor.mapHomologicalComplex (.up ℤ)).map
      (V.functor.map (closedModuleMap a ha))) =
    DerivedCategory.Q.map ((J.functor.mapHomologicalComplex (.up ℤ)).map
      (V.functor.map (closedModuleMap b hb))) := by
  have he := (homOf_eq_iff k ((mem_dgCycles k).mpr ha) ((mem_dgCycles k).mpr hb)).mpr h
  have hf := V.etaleRealization_map J a ha
  rw [he] at hf
  exact eq_of_heq (hf.symm.trans (V.etaleRealization_map J b hb))
