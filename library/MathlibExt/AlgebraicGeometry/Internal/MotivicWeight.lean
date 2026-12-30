/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicEllipticConstant
public import MathlibExt.AlgebraicGeometry.Internal.MotivicQuinticModel

/-!
# A fifth-power obstruction on the common elliptic curve

For an elliptic `model a` over an algebraically closed field, the norm of `ellipticWeight a` is
minus the fifth power of a linear polynomial. A fifth root would be integral with norm of degree
one, which the coordinate ring excludes.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable {k L : Type} [Field k] [Field L]

/-- The second twist parameter multiplied by `a`, in Weierstrass coordinates. -/
def weight {R : Type} [CommRing R] (a x y : R) :=
  (a + x) * (a ^ 2 + (a - 1) * x) + (1 + a + x) * y

/-- Expression for the weight on the unscaled cubic. -/
theorem weight_eq {R : Type} [CommRing R] (a x y : R) :
    let d := 1 - x
    let c := y + a * d
    weight a (-a * x) (a * y) = a * (c * (1 + a * d) - a * d ^ 2) := by
  dsimp only [weight]; ring

private def integralWeight (a : k) : (model a).toAffine.CoordinateRing :=
  let W := (model a).toAffine
  ((C a + X) * ((C a) ^ 2 + (C a - 1) * X)) • (1 : W.CoordinateRing) +
    (1 + C a + X) • CoordinateRing.mk W X

private theorem norm_weight (a : k) :
    Algebra.norm k[X] (integralWeight a) = -((X + C a) ^ 5) := by
  unfold integralWeight
  rw [CoordinateRing.norm_smul_basis]
  simp only [model, _root_.map_add, _root_.map_pow, _root_.map_one, _root_.map_zero]
  ring

/-- The canonical rational function in the function field of the model. -/
def ellipticWeight (a : k) : (model a).toAffine.FunctionField :=
  let W := (model a).toAffine
  let i := algebraMap W.CoordinateRing W.FunctionField
  weight (algebraMap k W.FunctionField a) (i (CoordinateRing.mk W (C X)))
    (i (CoordinateRing.mk W X))

private theorem ellipticWeight_eq (a : k) :
    ellipticWeight a = algebraMap _ _ (integralWeight a) := by
  simp only [ellipticWeight, integralWeight, weight, CoordinateRing.smul, _root_.map_mul,
    _root_.map_add, _root_.map_sub, _root_.map_one, _root_.map_pow, mul_one]
  rfl

/-- For elliptic `model a` over an algebraically closed field, `ellipticWeight a` has no fifth root
in its function field, including in characteristic five. -/
theorem weight_not_fifth [IsAlgClosed k] {a : k} (hΔ : (model a).IsElliptic)
    (z : (model a).toAffine.FunctionField) : z ^ 5 ≠ ellipticWeight a := by
  let W := (model a).toAffine
  let A := W.CoordinateRing
  let i := algebraMap A W.FunctionField
  have hN : IsIntegrallyClosed A := elliptic_normal W
  intro h
  rw [ellipticWeight_eq] at h
  have hz : IsIntegral A z := IsIntegral.of_pow (by decide : 0 < 5) (by
    rw [h]; exact isIntegral_algebraMap)
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz
  have he : p ^ 5 = integralWeight a := by
    apply IsFractionRing.injective A W.FunctionField
    rw [map_pow, hp, h]
  have hd := congrArg (fun r : A => (Algebra.norm k[X] r).natDegree) he
  change (Algebra.norm k[X] (p ^ 5)).natDegree =
    (Algebra.norm k[X] (integralWeight a)).natDegree at hd
  rw [norm_weight, natDegree_neg, natDegree_pow, natDegree_X_add_C, map_pow, natDegree_pow] at hd
  exact CoordinateRing.natDegree_norm_ne_one p (by omega)

/-- The weights of opposite points on the cubic multiply to `(-(x + a))⁵`. -/
theorem weight_neg {a x y : L}
    (he : y ^ 2 + (1 + a) * x * y + a ^ 2 * y - (x ^ 3 + a * x ^ 2) = 0) :
    weight a x y * weight a x (-y - (1 + a) * x - a ^ 2) = (-(x + a)) ^ 5 := by
  unfold weight
  linear_combination -(1 + a + x) ^ 2 * he

private theorem fifth_of_cube {w z : L} (h : w ^ 3 = z ^ 5) : ∃ r : L, r ^ 5 = w := by
  obtain ⟨r, hr, _⟩ := (pow_eq_pow_iff_of_coprime (by decide : Nat.Coprime 3 5)).mp h
  exact ⟨r, hr.symm⟩

private theorem fifth_of_involution {w : L} (hw : w ≠ 0) (e : L ≃+* L) (he : e (e w) = w)
    (z : L) (hz : e w = w ^ 2 * z ^ 5 ∨ e w * w ^ 2 = z ^ 5) : ∃ r : L, r ^ 5 = w := by
  have hw' : e w ≠ 0 := (_root_.map_ne_zero e).mpr hw
  rcases hz with h | h
  · have h' := congrArg e h
    rw [he, map_mul, map_pow, map_pow] at h'
    have hz' : z ≠ 0 := by intro h₀; simp [h₀, hw'] at h
    have hez : e z ≠ 0 := (_root_.map_ne_zero e).mpr hz'
    apply fifth_of_cube (z := (z ^ 2 * e z)⁻¹)
    rw [inv_pow, ← one_div, eq_div_iff (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hz') hez))]
    apply mul_left_cancel₀ hw
    rw [mul_one]
    calc
      _ = (w ^ 2 * z ^ 5) ^ 2 * e z ^ 5 := by ring
      _ = w := by rw [← h, ← h']
  · have h' := congrArg e h
    rw [map_mul, map_pow, he, map_pow] at h'
    have hez : e z ^ 5 ≠ 0 := h' ▸ mul_ne_zero hw (pow_ne_zero _ hw')
    apply fifth_of_cube (z := z ^ 2 / e z)
    rw [div_pow, eq_div_iff hez, ← h', ← pow_mul, Nat.mul_comm, pow_mul, ← h]
    ring

/-- When an automorphism is an involution up to negation, it cannot act by squaring on
this nonzero fifth-power class. -/
theorem not_square_action {w : L} (hw : ∀ r : L, r ^ 5 ≠ w)
    (e ι : L ≃+* L) (he : e (e w) = w ∨ e (ι (e (ι w))) = w)
    (r : L) (hi : w * ι w = r ^ 5) (z : L) : e w ≠ w ^ 2 * z ^ 5 := by
  intro hz
  have hn : w ≠ 0 := by intro h; exact hw 0 (by simp [h])
  have hew : e w ≠ 0 := (_root_.map_ne_zero _).mpr hn
  suffices ∃ s, s ^ 5 = w by obtain ⟨s, hs⟩ := this; exact hw s hs
  rcases he with h | h
  · exact fifth_of_involution hn e h z (.inl hz)
  · refine fifth_of_involution hn (ι.trans e) h (e r / z) (.inr ?_)
    have hz' : z ≠ 0 := by intro h₀; simp [h₀, hew] at hz
    have h' := congrArg e hi
    rw [map_mul, map_pow] at h'
    change e (ι w) * w ^ 2 = _
    rw [div_pow, eq_div_iff (pow_ne_zero _ hz'), ← h', hz]
    ring

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
