/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedPrestackMappingModel

/-!
# Horns and change of affine in the constructed mapping prestack

Fill a horn in the literal enriched Hom, and change affine along the weak augmentation
`Q(A) ⟶ A`. The latter comparison is the actual precomposition map on mapping spaces.
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels (WeakEquivalence)
open scoped Simplicial

universe u
variable {k : Type u} [CommRing k] (Q : AlgebraReplacementFunctor k)
    (X F : DerivedPrestack.{u, u + 1} k) (R : FibrantReplacement F.functor) (A : SAlg k)

example {n : ℕ} {i : Fin (n + 2)}
    (h : (Λ[n + 1, i] : SSet) ⟶ mapping k (affineMapping k Q A ⊗ X.functor) R.model) :
    ∃ filler : Δ[n + 1] ⟶ mapping k (affineMapping k Q A ⊗ X.functor) R.model,
      h = Λ[n + 1, i].ι ≫ filler := by
  let M := derived_mapping_prestack k Q X F R
  have hKan := M.prestack.kan A
  rw [M.functor_eq, mappingPrestackFunctor_obj] at hKan
  exact SSet.KanComplex.hornFilling h

example : WeakEquivalence
    (((mappingBifunctor k).map ((affineTimes k Q X.functor).map (Q.augmentation.app A).op).op).app
      R.model) := by
  let M := derived_mapping_prestack k Q X F R
  have h := M.prestack.map_weak (Q.augmentation.app A) (Q.trivialFibration A).2
  rw [M.functor_eq] at h
  exact h
