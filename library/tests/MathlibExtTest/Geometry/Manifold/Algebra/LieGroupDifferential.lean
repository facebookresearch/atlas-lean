/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import MathlibExt.Geometry.Manifold.Algebra.LieGroupDifferential

/-!
# Tests for the differentials of the group operations and constant rank

Concrete instances on the circle and on the units of `ℝ`.
-/

@[expose] public section

open scoped Manifold

namespace MathlibExtTest.Geometry.Manifold.Algebra.LieGroupDifferential

-- The circle: the differential of multiplication at `(1, 1)` is addition of tangent vectors.
example (X Y : TangentSpace (𝓡 1) (1 : Circle)) :
    mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) (fun p : Circle × Circle ↦ p.1 * p.2) (1, 1) (X, Y) =
      X + Y :=
  mfderiv_mul_one_one_apply X Y

-- The circle: the differential of inversion at `1` is minus the identity.
example : mfderiv (𝓡 1) (𝓡 1) (fun z : Circle ↦ z⁻¹) 1 =
    -ContinuousLinearMap.id ℝ (TangentSpace (𝓡 1) (1 : Circle)) :=
  mfderiv_inv_one

-- The units of `ℝ`, with the model `𝓘(ℝ, ℝ)`: inversion again differentiates to negation.
example (X : TangentSpace 𝓘(ℝ, ℝ) (1 : ℝˣ)) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝˣ ↦ u⁻¹) 1 X = -X :=
  mfderiv_inv_one_apply X

-- Any endomorphism of the circle differentiable at `z` has the same rank at `z` as at `1`.
example (f : Circle →* Circle) (z : Circle) (hz : MDifferentiableAt (𝓡 1) (𝓡 1) f z) :
    Module.rank ℝ (LinearMap.range (mfderiv (𝓡 1) (𝓡 1) f z).toLinearMap) =
      Module.rank ℝ (LinearMap.range (mfderiv (𝓡 1) (𝓡 1) f 1).toLinearMap) :=
  MonoidHom.rank_range_mfderiv_eq f hz

-- A concrete homomorphism: the identity of the circle.
example (z : Circle) :
    Module.rank ℝ (LinearMap.range
        (mfderiv (𝓡 1) (𝓡 1) (MonoidHom.id Circle) z).toLinearMap) =
      Module.rank ℝ (LinearMap.range
        (mfderiv (𝓡 1) (𝓡 1) (MonoidHom.id Circle) 1).toLinearMap) :=
  MonoidHom.rank_range_mfderiv_eq (MonoidHom.id Circle) mdifferentiableAt_id

-- Right multiplication by a fixed element is equivariant for the transitive action of the circle
-- on itself by left multiplication, so it has constant rank.
example (h z w : Circle) :
    Module.rank ℝ (LinearMap.range (mfderiv (𝓡 1) (𝓡 1) (· * h) z).toLinearMap) =
      Module.rank ℝ (LinearMap.range (mfderiv (𝓡 1) (𝓡 1) (· * h) w).toLinearMap) := by
  have : ContMDiffConstSMul (𝓡 1) 1 Circle Circle := ⟨fun _ ↦ contMDiff_mul_left⟩
  have hd := (contMDiff_mul_right (I := 𝓡 1) (n := 1) (a := h)).mdifferentiable one_ne_zero
  exact rank_range_mfderiv_eq_of_isPretransitive (Γ := Circle)
    (fun g x ↦ smul_mul_assoc g x h) (hd z) w

-- The action of a group element as a diffeomorphism, and its inverse.
example (g z : Circle) :
    have : ContMDiffConstSMul (𝓡 1) ⊤ Circle Circle := ⟨fun _ ↦ contMDiff_mul_left⟩
    Diffeomorph.constSMul (𝓡 1) ⊤ g z = g * z ∧
      (Diffeomorph.constSMul (𝓡 1) ⊤ g).symm z = g⁻¹ * z :=
  ⟨rfl, rfl⟩

end MathlibExtTest.Geometry.Manifold.Algebra.LieGroupDifferential
