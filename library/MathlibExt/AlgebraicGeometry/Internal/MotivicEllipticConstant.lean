/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicRationalDomain
public import MathlibExt.AlgebraicGeometry.EllipticCurve.CoordinateRingDVR
public import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# Obstruction to a rational parametrisation of a Weierstrass cubic

For a smooth Weierstrass curve over algebraically closed `k` with an affine `k`-point, a
nonconstant first coordinate over `RatFunc k` would make the coordinate ring principal,
contradicting the ideal class of the given point.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable {k : Type} [Field k] [IsAlgClosed k] {W : Affine k} [W.IsElliptic]

omit [IsAlgClosed k] in
private theorem not_principal {a b : k} (hab : W.Equation a b) :
    ¬ IsPrincipalIdealRing W.CoordinateRing := by
  classical
  intro h
  have hcard := card_classGroup_eq_one (R := W.CoordinateRing)
  obtain ⟨c, hc⟩ := Fintype.card_eq_one_iff.mp hcard
  have hs : Subsingleton (ClassGroup W.CoordinateRing) := ⟨fun x y => (hc x).trans (hc y).symm⟩
  have hn := W.equation_iff_nonsingular.mp hab
  exact Point.some_ne_zero hn (Point.toClass_injective (Subsingleton.elim _ _))

/-- Over an algebraically closed field, the affine coordinate ring of a smooth Weierstrass
curve is integrally closed. -/
theorem elliptic_normal (W : Affine k) [W.IsElliptic] : IsIntegrallyClosed W.CoordinateRing := by
  have h : IsDedekindDomain W.CoordinateRing :=
    isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mpr
      ⟨inferInstance, fun _ hp _ => CoordinateRing.isDiscreteValuationRing_localization hp⟩
  infer_instance

private theorem not_embedding {a b : k} (hab : W.Equation a b)
    (f : W.CoordinateRing →ₐ[k] RatFunc k) (hf : Function.Injective f)
    (ht : Transcendental k (f (CoordinateRing.mk W (C X)))) : False := by
  have hnormal := elliptic_normal W
  let F : W.FunctionField →ₐ[k] RatFunc k := IsFractionRing.liftAlgHom hf
  apply not_principal hab
  apply principal_of_parametrization F (x := CoordinateRing.mk W (C X))
  intro ha
  apply ht
  have h := ha.algHom F
  rw [show F (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X))) =
    f (CoordinateRing.mk W (C X)) by
      dsimp only [F]
      rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
      rfl] at h
  exact h

/-- Over an algebraically closed field `k`, if a smooth Weierstrass curve has an affine `k`-point,
the first coordinate of every affine `RatFunc k`-point is constant. -/
theorem elliptic_constant {a b : k} (hab : W.Equation a b) {x y : RatFunc k}
    (hxy : (W.map (algebraMap k (RatFunc k))).Equation x y) : ∃ c : k, x = RatFunc.C c := by
  by_contra h
  have ht := RatFunc.transcendental_of_ne_C x h
  have he : W.polynomial.eval₂ (aeval (R := k) x).toRingHom y = 0 := by
    rw [equation_iff'] at hxy
    simp only [polynomial, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, map_pow, aeval_C, aeval_X]
    simpa only [WeierstrassCurve.map, add_mul, mul_assoc, add_assoc] using hxy
  let f : W.CoordinateRing →ₐ[k] RatFunc k := {
    toRingHom := AdjoinRoot.lift (aeval (R := k) x).toRingHom y he
    commutes' := fun r => by
      change AdjoinRoot.lift _ y he (AdjoinRoot.mk _ (C (C r))) = _
      rw [AdjoinRoot.lift_mk, eval₂_C]
      exact aeval_C _ _ }
  have hf : f (CoordinateRing.mk W (C X)) = x := by
    change AdjoinRoot.lift _ y he (AdjoinRoot.mk _ (C X)) = _
    rw [AdjoinRoot.lift_mk, eval₂_C]
    exact aeval_X _
  apply not_embedding hab f _ (by rw [hf]; exact ht)
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hk
  have hp : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  obtain ⟨c, d, _, heq⟩ := CoordinateRing.exists_eq_XYIdeal hk
  have hm : CoordinateRing.XClass W c ∈ RingHom.ker f := by
    rw [heq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  rw [RingHom.mem_ker, CoordinateRing.XClass, map_sub, map_sub, map_sub, hf, sub_eq_zero] at hm
  exact h ⟨c, hm.trans (f.commutes c)⟩

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal
