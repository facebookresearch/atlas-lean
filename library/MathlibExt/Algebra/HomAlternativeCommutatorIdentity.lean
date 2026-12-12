/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# A commutator identity in Hom-alternative algebras

Let `μ` be a bilinear multiplication and `α` a linear twisting map on a vector space over a field,
satisfying the left and right Hom-alternative identities (in linearized form). Neither
multiplicativity of `α` nor characteristic zero is needed. Then the cyclic sum of the
Hom-commutators `[[x, y], α z]` equals `6` times the Hom-associator
`μ (μ x y) (α z) - μ (α x) (μ y z)`.

## Main declarations

* `LinearMap.cyclic_hom_commutator_eq_six_smul_hom_associator`
-/

@[expose] public section

namespace LinearMap

/-- If `μ` and `α` satisfy the linearized left and right Hom-alternative laws, the
cyclic sum of `[[x, y], α z]` equals `6 • as(x, y, z)` where `as` is the Hom-associator. -/
theorem cyclic_hom_commutator_eq_six_smul_hom_associator
    {𝕜 A : Type*} [Field 𝕜] [AddCommGroup A] [Module 𝕜 A]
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
  simp only [map_sub, LinearMap.sub_apply] at *
  linear_combination (norm := module) (-5 : 𝕜) • L1 + (-3 : 𝕜) • L2 + (-1 : 𝕜) • L3 + (4 : 𝕜) • R2 + (2 : 𝕜) • R3

end LinearMap
