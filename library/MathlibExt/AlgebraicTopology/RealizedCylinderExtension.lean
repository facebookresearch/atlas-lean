/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.IntervalCylinderCorner
public import MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
import MathlibExt.AlgebraicGeometry.SimplicialWeakCobase
import MathlibExt.AlgebraicTopology.SimplicialSet.RealizationProduct.ProductMaps
import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalenceLaws

/-!
# Weak equivalences of relative cylinders

Let `i` be a simplicial monomorphism whose realization is a weak homotopy equivalence.
Taking its product with the interval or its pair of vertices preserves this weak equivalence.
Attaching both caps to the side is a pushout along the product of the vertex pair with `i`,
which is also mono. Thus the side inclusion realizes to a homotopy equivalence, and the
comparison from the pushout to the full cylinder realizes to a weak homotopy equivalence.
-/

noncomputable section

open CategoryTheory MonoidalCategory ContinuousMap
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial

universe u

namespace SSet.IntervalCylinder

variable {A B : SSet.{u}} (i : A ⟶ B)

/-- If a simplicial monomorphism `i` induces a weak homotopy equivalence on realization,
then so does its pushout product with the two vertices of the simplicial interval. -/
public theorem weakEquivalence_corner [Mono i] (hi : WeakEquivalence i) :
    WeakEquivalence (corner i).ι := by
  have prod_weak (K : SSet.{u}) : WeakEquivalence (K ◁ i) := by
    have hid : WeakEquivalence (𝟙 K) := by
      rw [WeakEquivalence, toTop.map_id]
      exact IsWeakHomotopyEquivalence.ofEquiv (HomotopyEquiv.refl (toTop.obj K))
    rw [← id_tensorHom]
    exact weakEquivalence_tensorHom hid hi
  have : Mono (vertices ◁ i) := (tensorLeft vertices).map_mono i
  obtain ⟨e, he⟩ := realizesEquiv_of_pushout (corner i).isPushout.flip (prod_weak vertices)
  have h : WeakEquivalence ((corner i).inl ≫ (corner i).ι) := by
    rw [Functor.PushoutObjObj.inl_ι]
    exact prod_weak Δ[1]
  rw [WeakEquivalence, toTop.map_comp] at h
  let f := toTop.map (corner i).ι
  let g := toTop.map (corner i).inl
  have ht : (TopCat.ofHom e.invFun ≫ g ≫ f).hom.Homotopic f.hom := by
    change (f.hom.comp ((toTop.map (corner i).inl).hom.comp e.invFun)).Homotopic f.hom
    rw [← he]
    exact (Homotopic.refl f.hom).comp e.right_inv
  apply (IsWeakHomotopyEquivalence.homotopic_iff ht).mp
  exact (IsWeakHomotopyEquivalence.comp_weak_iff _ h).mpr
    (IsWeakHomotopyEquivalence.ofEquiv e.symm)

end SSet.IntervalCylinder
