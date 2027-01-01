/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ScalarIntervalClasses
public import MathlibExt.AlgebraicGeometry.OrdinaryEdgeHomotopy
import MathlibExt.AlgebraicGeometry.DerivedNativeComplexTruncation

/-!
# Classical complex groupoid comparison

The realized interval classes give isomorphisms between the associated derived
étale objects. Their two-simplex law gives descent to the fundamental groupoid
of the full subcomplex of universally glueable vertices.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
open MathlibExt.AlgebraicGeometry.NativeIdentityComplexesStack
open MathlibExt.AlgebraicGeometry.DerivedNativeComplexTruncation
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial

universe u

set_option backward.isDefEq.respectTransparency false

public noncomputable section

/-- Construct the classical groupoid comparison, fixing every actual vertex and edge image. -/
def classical_complex_groupoid_comparison (k : Type u) [CommRing k]
    (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N)
    (R : DGFrame k (oppositeCategory (scalarCategory k))) (r : ScalarFramePoint R)
    (I : ScalarFrameInterval r) (P : StrictPerfectSystem N S) (A : CommAlgCat.{u} k)
    (F : ScalarFrameEdgeMaps I P A) (C : OrdinaryCoefficientSource N A) (V : OrdinaryModuleSource C)
    (O : ∀ X : Scheme.{u}, EtaleStructureSource X) (L : EtalePullbackSystem O)
    (J : AffineEtaleModuleSource O (ordinaryRing A)) : ClassicalComplexComparison F V L J := by
  let ι : universallyGlueableSpace r P A V L J ⟶ (underivedModuliFunctor R P).obj A :=
    (((underivedModuliFunctor R P).obj A).fullEnhancedSubcategory
      (IsUniversallyGlueableVertex r P A V L J)).ι
  let H := V.etaleRealization J
  let obj (x : (universallyGlueableSpace r P A V L J) _⦋0⦌) : ComplexesFibre L J :=
    ⟨⟨H.obj (DGHomotopyCategory.of k (vertexModule r P A x.val)), by
      rw [V.etaleRealization_obj]
      exact (SSet.mem_fullEnhancedSubcategory_obj_zero_iff _ x.val).mp x.property⟩⟩
  let map {x y : (universallyGlueableSpace r P A V L J) _⦋0⦌} (e : SSet.Edge x y) :
      obj x ⟶ obj y := by
    have := F.isIso_edgeClass (e.map ι)
    exact ⟨(ComplexesProperty L J).isoMk (H.mapIso (asIso (F.edgeClass (e.map ι))))⟩
  have comp {x y z : (universallyGlueableSpace r P A V L J) _⦋0⦌}
      {e : SSet.Edge x y} {f : SSet.Edge y z} {g : SSet.Edge x z} (t : e.CompStruct f g) :
      map e ≫ map f = map g := by
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    exact (H.map_comp (F.edgeClass (e.map ι)) (F.edgeClass (f.map ι))).symm.trans
      (congrArg H.map (F.edgeClass_comp (t.map ι)))
  refine ⟨SSet.FundamentalGroupoid.desc obj map comp, ?_, ?_⟩
  · intro x
    exact V.etaleRealization_obj J (vertexModule r P A x.val)
  · intro x y e
    rw [SSet.FundamentalGroupoid.desc_map_homMk]
    exact V.etaleRealization_map J (F.map (e.map ι)) (F.closed (e.map ι))
