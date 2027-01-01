/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFLineScalarDescent

open AlgebraicGeometry

universe u

-- Rescaling a frame by a unit gives the ratio of its images on the two factors.
example {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    (t : Sˣ) (p : Ideal S) (hp : p ≠ ⊤) :
    ∃ x : S, x ∉ p ∧ ∀ {B : Type u} [CommRing B] [Algebra R B] (a b : S →ₐ[R] B),
      a x = a (t : S) * b (↑t⁻¹ : S) * b x := by
  apply exists_scalar_of_flat_cocycle (R := R)
    (fun a b => a (t : S) * b (↑t⁻¹ : S)) _ _ _ p hp
  · intros; rw [map_mul]; rfl
  · intros; rw [← map_mul, Units.mul_inv, map_one]
  · intro B _ _ a b d
    rw [mul_assoc, ← mul_assoc (b _), ← map_mul, Units.inv_mul, map_one, one_mul]
