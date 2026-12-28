/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
 MathlibExt.NumberTheory.PrimitiveGaussianGeneratorsInTheHamiltonOrderOfReducedDiscriminantSixtyFour

import Mathlib

open MetaMathlibExt
open scoped Quaternion

/-- No optimal Gaussian generator has conductor 8 (index 7). -/
example :
    {α : ℍ[ℚ] | α ∈ {q : ℍ[ℚ] | ∃ a x y z : ℤ, q = ⟨a, 2 * x, 2 * y, 4 * z⟩} ∧
      α * α = -((8 : ℕ) : ℍ[ℚ]) ^ 2 ∧
      ∀ r s : ℚ, (r : ℍ[ℚ]) + s • α ∈ {q : ℍ[ℚ] | ∃ a x y z : ℤ, q = ⟨a, 2 * x, 2 * y, 4 * z⟩} →
        (∃ m : ℤ, r = m) ∧ ∃ n : ℤ, s = n}.encard = 0 :=
  (primitive_gaussian_generators_in_the_hamilton_order_of_reduced_discriminant_sixty_four
    |>.2.2.2.2.2.2 7).1

/-- Conductor 54 (index 53) has exactly 144 optimal Gaussian generators. -/
example :
    {α : ℍ[ℚ] | α ∈ {q : ℍ[ℚ] | ∃ a x y z : ℤ, q = ⟨a, 2 * x, 2 * y, 4 * z⟩} ∧
      α * α = -((54 : ℕ) : ℍ[ℚ]) ^ 2 ∧
      ∀ r s : ℚ, (r : ℍ[ℚ]) + s • α ∈ {q : ℍ[ℚ] | ∃ a x y z : ℤ, q = ⟨a, 2 * x, 2 * y, 4 * z⟩} →
        (∃ m : ℤ, r = m) ∧ ∃ n : ℤ, s = n}.encard = 144 :=
  (primitive_gaussian_generators_in_the_hamilton_order_of_reduced_discriminant_sixty_four
    |>.2.2.2.2.2.2 53).1
