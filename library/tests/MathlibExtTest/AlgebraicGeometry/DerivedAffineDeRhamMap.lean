/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedAffineDeRhamMap

/-!
# Checking the affine de Rham map in coordinates

For each nonnegative weight `p : ℕ`, the coordinate test identifies the component in degree `a`
with the normalized form map in degree `a + p`. A separate test checks that the composite in
the mixed differential square from weight `-1` to weight `0` is zero.
-/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels

universe u

variable {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k} {A B : SAlg k}
  {M : SimplicialDRModel (Q.functor.obj A)} {N : SimplicialDRModel (Q.functor.obj B)}
  (D : AffineDRModel Q A M) (E : AffineDRModel Q B N) (f : A ⟶ B)
  (g : SimplicialDRMap M N (Q.functor.map f))

example (p : ℕ) (a : ℤ) :
    ((D.weightIso p).inv ≫ (derived_affine_deRham_map k Q A B M N D E f g).map.map p ≫
      (E.weightIso p).hom).f a = (normalizedFormMap g p).f (a + p) := by
  rw [(derived_affine_deRham_map k Q A B M N D E f g).weight_eq, Iso.inv_hom_id_assoc]
  rfl

example (a b : ℤ) (h : a + (-1 : ℤ) = b) :
    (D.graded.epsilon (-1)).v a b h ≫
      ((derived_affine_deRham_map k Q A B M N D E f g).map.map 0).f b = 0 := by
  let φ := derived_affine_deRham_map k Q A B M N D E f g
  have hz : φ.map.map (-1) = 0 := (D.negative (-1) (by decide)).eq_of_src _ _
  simpa only [Int.reduceNeg, Int.reduceAdd, hz, HomologicalComplex.zero_f, Limits.zero_comp] using
    φ.map.epsilon (-1) a b h
