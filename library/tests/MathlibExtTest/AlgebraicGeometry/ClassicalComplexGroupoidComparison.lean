/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ClassicalComplexGroupoidComparison

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels
open scoped Simplicial

universe u

variable (k : Type u) [CommRing k]
  (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N)
  (R : DGFrame k (oppositeCategory (scalarCategory k))) (r : ScalarFramePoint R)
  (I : ScalarFrameInterval r) (P : StrictPerfectSystem N S) (A : CommAlgCat.{u} k)
  (F : ScalarFrameEdgeMaps I P A) (C : OrdinaryCoefficientSource N A) (V : OrdinaryModuleSource C)
  (O : ∀ X : Scheme.{u}, EtaleStructureSource X) (L : EtalePullbackSystem O)
  (J : AffineEtaleModuleSource O (ordinaryRing A))

example (x : (universallyGlueableSpace r P A V L J) _⦋0⦌) :
    ((classical_complex_groupoid_comparison k N S R r I P A F C V O L J).functor.obj
      (SSet.FundamentalGroupoid.mk x)).of.obj = vertexEtaleDerived r P A V J x.val :=
  (classical_complex_groupoid_comparison k N S R r I P A F C V O L J).vertex_eq x

example {x y : (universallyGlueableSpace r P A V L J) _⦋0⦌} (e : SSet.Edge x y) :
    HEq ((classical_complex_groupoid_comparison k N S R r I P A F C V O L J).functor.map
      (SSet.FundamentalGroupoid.homMk e)).iso.hom.hom
      (nativeEdgeEtaleMap F V J
        (e.map (((underivedModuliFunctor R P).obj A).fullEnhancedSubcategory
          (IsUniversallyGlueableVertex r P A V L J)).ι)) :=
  (classical_complex_groupoid_comparison k N S R r I P A F C V O L J).edge_eq e
