/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicQuinticModel
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Generic coordinates on the common cubic

For `a ≠ 0`, realise the cubic in a domain from which every solution over a `k`-algebra is obtained
by specialisation. Localisation supplies the units used on the forward chart.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

private theorem model_lift (a : k) (x y : B) (hc : cubic (algebraMap k B a) x y = 0) :
    let W := (model a).toAffine
    ∃ f : W.CoordinateRing →ₐ[k] B,
      f (CoordinateRing.mk W (C X)) = -(algebraMap k B a) * x ∧
      f (CoordinateRing.mk W X) = algebraMap k B a * y := by
  intro W
  let b := algebraMap k B a
  let i : k[X] →ₐ[k] B := aeval (-b * x)
  have he : W.polynomial.eval₂ i.toRingHom (b * y) = 0 := by
    have heq := model_eq b x y
    rw [show cubic b x y = 0 from hc, mul_zero] at heq
    simp only [W, polynomial, i, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_add, aeval_C, aeval_X]
    simpa only [model, map_zero, map_one, map_add, map_pow, b, add_mul, mul_assoc, add_assoc]
      using heq
  refine ⟨AdjoinRoot.liftAlgHom W.polynomial i (b * y) he, ?_, ?_⟩
  · exact (AdjoinRoot.liftAlgHom_of _ i _ he X).trans (aeval_X _)
  · exact AdjoinRoot.liftAlgHom_root _ i _ he

private theorem generic_model (a : k) :
    let W := (model a).toAffine
    let R := W.CoordinateRing
    let x := CoordinateRing.mk W (C X)
    let y := CoordinateRing.mk W X
    let b := algebraMap k R a
    y ^ 2 + (1 + b) * x * y + b ^ 2 * y - (x ^ 3 + b * x ^ 2 + 0 * x + 0) = 0 := by
  intro W R x y b
  let f := CoordinateRing.mk W
  have he : f W.polynomial = 0 := AdjoinRoot.mk_self
  have ha : f (C (C a)) = b := rfl
  change f (X ^ 2 + C (C (1 + a) * X + C (a ^ 2)) * X -
    C (X ^ 3 + C a * X ^ 2 + C 0 * X + C 0)) = 0 at he
  simp only [_root_.map_zero, _root_.map_one, _root_.map_add, _root_.map_mul, _root_.map_pow,
    _root_.map_sub, ha] at he
  rw [add_mul, ← add_assoc] at he
  exact he

/-- For `a ≠ 0`, there exists a domain realising the cubic and specialising to every solution of
its equation. -/
theorem exists_cubic {a : k} (ha : a ≠ 0) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : IsDomain R) (x y : R),
      cubic (algebraMap k R a) x y = 0 ∧
      ∀ (S : Type) [_r : CommRing S] [_a : Algebra k S] (u v : S),
        cubic (algebraMap k S a) u v = 0 → ∃ f : R →ₐ[k] S, f x = u ∧ f y = v := by
  let W := (model a).toAffine
  let R := W.CoordinateRing
  let b := algebraMap k R a
  let r := algebraMap k R a⁻¹
  let X₀ := CoordinateRing.mk W (C X)
  let Y₀ := CoordinateRing.mk W X
  let x := -(r * X₀)
  let y := r * Y₀
  have hbr : b * r = 1 := by rw [show b = _ from rfl, show r = _ from rfl, ← map_mul,
    mul_inv_cancel₀ ha, map_one]
  refine ⟨R, inferInstance, inferInstance, inferInstance, x, y, ?_, ?_⟩
  · have he := model_eq b x y
    have hx : -b * x = X₀ := by rw [show x = _ from rfl, neg_mul_neg, ← mul_assoc, hbr, one_mul]
    have hy : b * y = Y₀ := by rw [show y = _ from rfl, ← mul_assoc, hbr, one_mul]
    dsimp only [model] at he
    rw [hx, hy] at he
    have hc : b ^ 2 * cubic b x y = 0 := he.symm.trans (generic_model a)
    exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ ((_root_.map_ne_zero _).mpr ha))
  · intro S _ _ u v h
    obtain ⟨f, hx, hy⟩ := model_lift a u v h
    have hr : f r = algebraMap k S a⁻¹ := f.commutes _
    refine ⟨f, ?_, ?_⟩
    · change f (-(r * CoordinateRing.mk (model a).toAffine (C X))) = u
      rw [map_neg, map_mul, hr, hx, neg_mul, mul_neg, neg_neg, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ ha, map_one, one_mul]
    · change f (r * CoordinateRing.mk (model a).toAffine X) = v
      rw [map_mul, hr, hy, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
