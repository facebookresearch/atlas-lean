/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonClassicalVertexIsAffinePerfect

/-!
# Consequences of affine perfection of classical vertices

The universally glueable vertices are those whose negative self-Ext groups vanish after every
field-valued base change, and the étale derived object of every vertex has bounded cohomology.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open scoped Simplicial

namespace MathlibExtTest.AlgebraicGeometry
namespace DerivedClassicalComplexComparisonClassicalVertexIsAffinePerfect

universe u

attribute [local instance] HasDerivedCategory.standard

variable (k : Type u) [CommRing k] (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N)
  (R : DGFrame k (oppositeCategory (scalarCategory k))) (r : ScalarFramePoint R)
  (P : StrictPerfectSystem N S) (A : CommAlgCat.{u} k)
  (C : OrdinaryCoefficientSource N A) (V : OrdinaryModuleSource C)
  (O : ∀ X : Scheme.{u}, EtaleStructureSource X)
  (J : AffineEtaleModuleSource O (ordinaryRing A))
  (E : ((underivedModuliFunctor R P).obj A) _⦋0⦌)

/-- Perfection is automatic, so only the condition on negative self-Ext cuts out the glueable
vertices. -/
example (L : EtalePullbackSystem O) :
    IsUniversallyGlueableVertex r P A V L J E ↔
      HasNoNegativeFibreExt L (ordinaryRing A) (vertexEtaleDerived r P A V J E) :=
  ⟨fun h => h.2, fun h => ⟨classical_vertex_is_affine_perfect k N S R r P A C V O J E, h⟩⟩

/-- The étale derived object of a vertex has cohomology only in finitely many degrees. -/
example : ∃ a b : ℤ, (vertexEtaleDerived r P A V J E).IsGE a ∧
    (vertexEtaleDerived r P A V J E).IsLE b := by
  obtain ⟨K, ⟨e⟩⟩ := classical_vertex_is_affine_perfect k N S R r P A C V O J E
  let L := associatedEtaleComplex J K.complex
  have h (n : ℤ) (hn : n < K.lower ∨ K.upper < n) : IsZero (L.X n) :=
    J.functor.map_isZero (K.outside n hn)
  have : L.IsStrictlyGE K.lower := (L.isStrictlyGE_iff _).2 fun i hi => h i (.inl hi)
  have : L.IsStrictlyLE K.upper := (L.isStrictlyLE_iff _).2 fun i hi => h i (.inr hi)
  have e' : DerivedCategory.Q.obj L ≅ vertexEtaleDerived r P A V J E := e.symm
  exact ⟨K.lower, K.upper, DerivedCategory.TStructure.t.isGE_of_iso e' _,
    DerivedCategory.TStructure.t.isLE_of_iso e' _⟩

end DerivedClassicalComplexComparisonClassicalVertexIsAffinePerfect
end MathlibExtTest.AlgebraicGeometry
