/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicTranslate
public import MathlibExt.AlgebraicGeometry.Internal.MotivicWeight

/-!
# Comparing the fifth-power classes on the elliptic field

For an elliptic `model a` over algebraically closed `k` with nonzero `c₄,c₆`, compare the images of
the weight under `k`-automorphisms using the negation involution and fifth powers.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open WeierstrassCurve WeierstrassCurve.Affine

variable {k : Type} [Field k] [IsAlgClosed k] {a : k}

/-- The function field of the chosen Weierstrass model. -/
abbrev CubicField (a : k) := (model a).toAffine.FunctionField

private theorem inverse_class [DecidableEq k] (hΔ : (model a).IsElliptic) :
    let ι : CubicField a ≃ₐ[k] CubicField a := negEquiv (model a) k
    ∃ r : CubicField a, ellipticWeight a * ι (ellipticWeight a) = r ^ 5 := by
  intro ι
  let x : CubicField a := genericX (model a) k
  let y : CubicField a := genericY (model a) k
  let b := algebraMap k (CubicField a) a
  have hx : ι x = x := negEquiv_genericX (model a) k
  have hy : ι y = -y - (1 + b) * x - b ^ 2 := by
    have he := negEquiv_genericY (model a) k
    let i := algebraMap k (CubicField a)
    change ι y = -y - i (1 + a) * x - i (a ^ 2) at he
    rw [map_add, map_one, map_pow] at he
    exact he
  have heq : y ^ 2 + (1 + b) * x * y + b ^ 2 * y - (x ^ 3 + b * x ^ 2) = 0 := by
    have he := generic_equation (model a) k
    rw [equation_iff'] at he
    let i := algebraMap k (CubicField a)
    have hr : y ^ 2 + i (1 + a) * x * y + i (a ^ 2) * y -
        (x ^ 3 + i a * x ^ 2 + i 0 * x + i 0) = 0 := he
    rw [map_add, map_one, map_pow, map_zero, zero_mul, add_zero, add_zero] at hr
    exact hr
  refine ⟨-(x + b), ?_⟩
  change weight b x y * ι (weight b x y) = _
  have he : ι (weight b x y) = weight b x (ι y) := by
    simp only [weight, map_mul, map_add, map_sub, map_one, map_pow, hx,
      show ι b = b from ι.commutes a]
  rw [he, hy]
  exact weight_neg heq

/-- Over an algebraically closed field, if `model a` is elliptic with `c₄,c₆ ≠ 0`, no
`k`-automorphism of `CubicField a` sends `ellipticWeight a` to its square modulo fifth powers. -/
theorem weight_obstruction (hΔ : (model a).IsElliptic) (h₄ : (model a).c₄ ≠ 0)
    (h₆ : (model a).c₆ ≠ 0) (e : CubicField a ≃ₐ[k] CubicField a) (z : CubicField a) :
    e (ellipticWeight a) ≠ ellipticWeight a ^ 2 * z ^ 5 := by
  classical
  let ι : CubicField a ≃ₐ[k] CubicField a := negEquiv (model a) k
  obtain ⟨r, hr⟩ := inverse_class hΔ
  exact not_square_action (weight_not_fifth hΔ) e.toRingEquiv ι.toRingEquiv
    (Elliptic.squares (model a) h₄ h₆ e (ellipticWeight a)) r hr z

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
