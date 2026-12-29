/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.KoszulComplex.TensorCoordinates

/-!
# Reduction of a tensor differential

Check that the differential in degree two vanishes on passage to a
further quotient defined by the image of the linear form.
-/

open CategoryTheory ModuleCat KoszulComplex

universe u

example {A D B L : Type u} [CommRing A] [CommRing D] [CommRing B]
    [AddCommGroup L] [Module D L] {P : ChainComplex (ModuleCat.{u} A) ℕ}
    {W : ℕ → ModuleCat.{u} A} {π : ∀ n, P.X n ⟶ W n} {p : A →+* D} {l : L →ₗ[D] D}
    (c : TensorCoordinates (P := P) (W := W) p l π)
    (f : A →+* B) (hf : Function.Surjective f) (hp : Function.Surjective p)
    (h : Ideal.comap p (LinearMap.range l) = RingHom.ker f) :
    (extendScalars f).map (P.d 2 1) = 0 := by
  apply extendScalars_map_zero f hf
  rw [c.range_d hp 1, h]
