/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IntersectionComplexes
import MathlibExt.AlgebraicGeometry.IntermediateExtension.Cover
import MathlibExt.AlgebraicGeometry.IntermediateExtension.Lift
import MathlibExt.AlgebraicGeometry.IntermediateExtension.Restriction

/-!
# Uniqueness of intermediate extension

For an open immersion of complex varieties with the characterized rational perverse
t-structures, lift the natural comparison on the open through spans in the heart.
The image and cokernel arguments use precisely the boundary conditions.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.IntersectionComplexesWanted

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open ComplexAnalytification PerverseSheaves IntersectionComplexes

attribute [local instance] HasDerivedCategory.standard

/-- The concrete minimal-extension conditions determine the functor up to
natural isomorphism. -/
public theorem intermediateExtension_unique {U X : ComplexScheme}
    [IsComplexVariety U] [IsComplexVariety X]
    [PerverseSheafTheory U] [PerverseSheafTheory X]
    (j : U ⟶ X) [IsOpenImmersion j.left]
    (J J' : IntermediateExtensionData j) : Nonempty (J.functor ≅ J'.functor) := by
  let t := perverseTStructure X
  let s := perverseTStructure U
  let R := IntermediateExtension.onHeart t s (IntermediateExtension.restrict j)
  let e : J.functor ⋙ R ≅ J'.functor ⋙ R :=
    ((Functor.FullyFaithful.ofFullyFaithful (perverseAmbient U)).whiskeringRight _).preimageIso
      (J.restriction ≪≫ J'.restriction.symm)
  have hz (P : PerverseSheaf X) (h : IsZero (R.obj P)) : IsBoundarySupported j P := by
    have : (perverseAmbient U).Additive := by unfold perverseAmbient; infer_instance
    exact (perverseAmbient U).map_isZero h
  let abelian (Y : ComplexScheme) [IsComplexVariety Y] [PerverseSheafTheory Y] :
      Abelian (PerverseSheaf Y) := by
    let u := perverseTStructure Y
    have := IntermediateExtension.heartProducts u
    exact Triangulated.AbelianSubcategory.abelian u.heart.ι
      (fun {_ _ _} f hn => IntermediateExtension.heartNegative u f hn)
      (IntermediateExtension.heartAdmissible u)
  let := abelian X
  let := abelian U
  obtain ⟨α, _⟩ := IntermediateExtension.isoOfSpans R J.functor J'.functor e
    (fun i P f hf h => J.noSubobjects i P f hf (hz P h))
    (fun i P f hf h => J.noQuotients i P f hf (hz P h))
    (fun i P f hf h => J'.noSubobjects i P f hf (hz P h))
    (fun i P f hf h => J'.noQuotients i P f hf (hz P h))
    (fun i => IntermediateExtension.commonSource t s _
      (IntermediateExtension.boundedAdjunction j (IntermediateExtension.openEmbedding j)
        (IntermediateExtension.constructible j)) (J.functor.obj i) (J'.functor.obj i)
          (e.hom.app i))
  exact ⟨α⟩

end WantedExt.AlgebraicGeometry.IntersectionComplexesWanted
