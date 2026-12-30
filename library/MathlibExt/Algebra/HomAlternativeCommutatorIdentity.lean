/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# A commutator identity in Hom-alternative algebras

Let `μ` be a bilinear multiplication and `α` a linear twisting map on a module over a
commutative semiring, satisfying the left and right Hom-alternative identities (in linearized
form). Neither multiplicativity of `α` nor characteristic zero is needed, and the scalars need
not form a field: the vector-space case over a field is a special case. Then the cyclic sum of
the Hom-commutators `[[x, y], α z]` equals `6` times the Hom-associator
`μ (μ x y) (α z) - μ (α x) (μ y z)`.

## Main declarations

* `LinearMap.cyclic_hom_commutator_eq_six_smul_hom_associator`
-/

@[expose] public section

namespace LinearMap

/-- If `μ` and `α` satisfy the linearized left and right Hom-alternative laws, the
cyclic sum of `[[x, y], α z]` equals `6 • as(x, y, z)` where `as` is the Hom-associator.
The scalars only need to form a commutative semiring; the case of a vector space over a
field is a special case. -/
theorem cyclic_hom_commutator_eq_six_smul_hom_associator
    {𝕜 A : Type*} [CommSemiring 𝕜] [AddCommGroup A] [Module 𝕜 A]
    (μ : A →ₗ[𝕜] A →ₗ[𝕜] A) (α : A →ₗ[𝕜] A)
    (h_alt_left : ∀ x y z : A,
      μ (μ x y) (α z) + μ (μ y x) (α z) - μ (α x) (μ y z) - μ (α y) (μ x z) = 0)
    (h_alt_right : ∀ x y z : A,
      μ (μ x y) (α z) + μ (μ x z) (α y) - μ (α x) (μ y z) - μ (α x) (μ z y) = 0)
    (x y z : A) :
    (μ (μ x y - μ y x) (α z) - μ (α z) (μ x y - μ y x))
    + (μ (μ z x - μ x z) (α y) - μ (α y) (μ z x - μ x z))
    + (μ (μ y z - μ z y) (α x) - μ (α x) (μ y z - μ z y))
    = (6 : 𝕜) • (μ (μ x y) (α z) - μ (α x) (μ y z)) := by
  have L1 := h_alt_left x y z
  have L2 := h_alt_left y z x
  have L3 := h_alt_left z x y
  have R2 := h_alt_right y z x
  have R3 := h_alt_right z x y
  have h6 : ∀ v : A, (6 : 𝕜) • v = (6 : ℤ) • v := fun v => by
    rw [show (6 : 𝕜) = ((6 : ℕ) : 𝕜) by norm_num, Nat.cast_smul_eq_nsmul, ← natCast_zsmul]
    norm_num
  rw [h6]
  simp only [map_sub, LinearMap.sub_apply] at *
  linear_combination (norm := module)
    (-5 : ℤ) • L1 + (-3 : ℤ) • L2 + (-1 : ℤ) • L3 + (4 : ℤ) • R2 + (2 : ℤ) • R3

end LinearMap
