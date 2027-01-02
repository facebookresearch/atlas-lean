/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicSurface
public import MathlibExt.AlgebraicGeometry.EllipticCurve.FunctionFieldBaseChange
import Mathlib.RingTheory.Valuation.IsTrivialOn

/-!
# Generic points and base change of the cubic

An affine solution with transcendental first coordinate induces an embedding of the function
field. After any extension of constants, a rational function becoming a scalar was a scalar
already. This last assertion follows by comparing coefficients on the integral model.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K]

/-- The generic first coordinate is transcendental over the coefficient field. -/
theorem Xf_transcendental (W : WeierstrassCurve k) : Transcendental k (Xf W) := by
  have := trivial_infinity W
  have hv : W.valuationAtInfinity (Xf W) = WithZero.exp 2 := W.valuationAtInfinity_affineX
  exact Valuation.transcendental_of_ne_one k (v := W.valuationAtInfinity) _
    ((Valuation.ne_zero_iff _).mp (hv.trans_ne WithZero.exp_pos.ne'))
    (by rw [hv, ← WithZero.exp_zero, WithZero.exp_injective.ne_iff]; decide)

/-- An affine solution with transcendental first coordinate gives a generic point. -/
theorem field_map [Algebra k K] (W : WeierstrassCurve k) {x y : K} (hx : Transcendental k x)
    (he : (W.baseChange K).toAffine.Equation x y) :
    ∃ i : W.toAffine.FunctionField →ₐ[k] K, i (Xf W) = x ∧ i (Yf W) = y := by
  let A := W.toAffine.CoordinateRing
  let j := aeval (R := k) x
  have hr : W.toAffine.polynomial.eval₂ j.toRingHom y = 0 := by
    rw [equation_iff'] at he
    simp only [polynomial, eval₂_sub, eval₂_pow, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
      j, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, map_pow, aeval_X, aeval_C]
    rw [add_mul, ← add_assoc]
    exact he
  let f : A →ₐ[k] K := AdjoinRoot.liftAlgHom W.toAffine.polynomial j y hr
  have hfx (p : k[X]) : f (algebraMap k[X] A p) = aeval x p :=
    AdjoinRoot.liftAlgHom_of _ j y hr p
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra h
    have hi : IsAlgebraic k[X] a := (Algebra.IsIntegral.isIntegral a).isAlgebraic
    obtain ⟨p, hp, b, hb⟩ := hi.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero h)
    apply hp
    apply transcendental_iff_injective.mp hx
    rw [← hfx, hb, map_mul, ha, zero_mul, map_zero]
  let i : W.toAffine.FunctionField →ₐ[k] K := IsFractionRing.liftAlgHom hf
  have hi (a : A) : i (algebraMap A W.toAffine.FunctionField a) = f a := by
    unfold i
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  refine ⟨i, (hi W.affineX).trans ((hfx X).trans (aeval_X _)), ?_⟩
  exact (hi W.affineY).trans (AdjoinRoot.liftAlgHom_root _ j _ hr)

private theorem scalar_of_mul_C {p q : k[X]} {i : k →+* K} {a : K} (hq : q ≠ 0)
    (he : p.map i = q.map i * C a) : ∃ b, i b = a := by
  have hn := leadingCoeff_ne_zero.mpr hq
  have hc := congrArg (fun r : K[X] => r.coeff q.natDegree) he
  rw [coeff_map, coeff_mul_C, coeff_map, coeff_natDegree] at hc
  refine ⟨p.coeff q.natDegree / q.leadingCoeff, ?_⟩
  rw [map_div₀, hc, mul_div_cancel_left₀ _ ((_root_.map_ne_zero _).mpr hn)]

private theorem scalar_ratio (W : WeierstrassCurve k) (i : k →+* K)
    (a b : W.toAffine.CoordinateRing) (hb : b ≠ 0) {c : K}
    (he : CoordinateRing.map W.toAffine i a =
      CoordinateRing.map W.toAffine i b * algebraMap K (W.map i).toAffine.CoordinateRing c) :
    ∃ d, i d = c := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
  obtain ⟨r, s, rfl⟩ := CoordinateRing.exists_smul_basis_eq b
  let A := (W.map i).toAffine.CoordinateRing
  let y : A := CoordinateRing.mk (W.map i).toAffine X
  have hmap (p q : k[X]) : CoordinateRing.map W.toAffine i
      (p • (1 : W.toAffine.CoordinateRing) + q • CoordinateRing.mk W.toAffine X) =
      p.map i • (1 : A) + q.map i • y := by
    rw [map_add, CoordinateRing.map_smul, CoordinateRing.map_smul, map_one,
      CoordinateRing.map_mk, Polynomial.map_X]
  rw [hmap, hmap] at he
  have hmul : (r.map i • (1 : A) + s.map i • y) * algebraMap K A c =
      (r.map i * C c) • (1 : A) + (s.map i * C c) • y :=
    CoordinateRing.smul_basis_mul_C (W' := (W.map i).toAffine) (C c) _ _
  rw [hmul] at he
  have hzero : (p.map i - r.map i * C c) • (1 : A) + (q.map i - s.map i * C c) • y = 0 := by
    rw [sub_smul, sub_smul, sub_add_sub_comm, he, sub_self]
  obtain ⟨h₁, h₂⟩ := CoordinateRing.smul_basis_eq_zero (W' := (W.map i).toAffine) hzero
  by_cases hr : r = 0
  · have hs : s ≠ 0 := fun h => hb (by simp [hr, h])
    exact scalar_of_mul_C hs (sub_eq_zero.mp h₂)
  · exact scalar_of_mul_C hr (sub_eq_zero.mp h₁)

/-- Extending the coefficients of a Weierstrass curve reflects membership in the scalars. -/
theorem reflect_constants (W : WeierstrassCurve k) (i : k →+* K) (z : W.toAffine.FunctionField)
    (c : K) (he : W.mapFunctionField i z = algebraMap K (W.map i).toAffine.FunctionField c) :
    ∃ d, z = algebraMap k W.toAffine.FunctionField d := by
  let A := W.toAffine.CoordinateRing
  let A' := (W.map i).toAffine.CoordinateRing
  let j := algebraMap A W.toAffine.FunctionField
  let j' := algebraMap A' (W.map i).toAffine.FunctionField
  have hj (p : A) : W.mapFunctionField i (j p) = j' (CoordinateRing.map W.toAffine i p) := by
    unfold j mapFunctionField
    rw [IsFractionRing.lift_algebraMap]; rfl
  obtain ⟨a, b, hb, ha⟩ := IsFractionRing.div_surjective A z
  have hn := nonZeroDivisors.ne_zero hb
  have hm : j b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr hn
  have he' : CoordinateRing.map W.toAffine i a =
      CoordinateRing.map W.toAffine i b * algebraMap K A' c := by
    apply IsFractionRing.injective A' (W.map i).toAffine.FunctionField
    change j' _ = j' _
    rw [map_mul, ← hj, ← hj, ← IsScalarTower.algebraMap_apply, ← he, ← map_mul]
    exact congrArg (W.mapFunctionField i) (mul_div_cancel₀ (j a) hm |>.symm.trans
      (congrArg (j b * ·) ha))
  obtain ⟨d, hd⟩ := scalar_ratio W i a b hn he'
  refine ⟨d, (W.mapFunctionField i).injective ?_⟩
  rw [he, mapFunctionField_algebraMap_const, hd]

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic
