/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidSeparabilityIdempotent

/-!
# Tilting additive maps compatible with `p`-th powers

Let `P ⟶ Q` be a map of affine untilts. An additive map from the power-bounded elements of `P` to
those of `Q`, linear over the latter and compatible with `p`-th powers modulo the square of a
uniformizer, induces a linear map between the integral tilts.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidTiltedTrace.Internal

open CategoryTheory
open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal
open IntegralTiltModels AffineUntiltingGeometry PerfectoidIntegralTilt.Internal
open PerfectoidUntiltModel.Internal PerfectoidUntiltingMaps.Internal
open PerfectoidSeparabilityIdempotent.Internal

variable {p : ℕ} [hp : Fact p.Prime]

/-- Reduction modulo the square of the uniformizer, as a ring homomorphism on the integral tilt. -/
theorem exists_reduction {Y : AffineUntilting p} (G : Frame Y) :
    ∃ (K : Type) (_ : CommRing K) (q : Y.pair.powerbounded →+* K)
      (ρ : IntegralRing p Y.pair →+* K), (∀ x, q x = 0 ↔ PreTilt.untilt (G.ϖ ^ 2) ∣ x) ∧
        (∀ a, ρ a = q (PreTilt.untilt a)) ∧ (∀ a, ρ a = 0 ↔ G.ϖ ^ 2 ∣ a) ∧
          q (p : Y.pair.powerbounded) = 0 := by
  obtain ⟨K, _, q, hq⟩ := exists_quotient_by (PreTilt.untilt (G.ϖ ^ 2) : Y.pair.powerbounded)
  have hqp : q (p : Y.pair.powerbounded) = 0 := by
    rw [hq, map_pow]
    exact G.isUniformizer.sq_dvd
  have hker : ∀ x ∈ Ideal.span {(p : Y.pair.powerbounded)}, q x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, hqp, zero_mul]
  let ρ : IntegralRing p Y.pair →+* K :=
    (Ideal.Quotient.lift (Ideal.span {(p : Y.pair.powerbounded)}) q hker).comp (PreTilt.coeff 0)
  have hρ : ∀ a, ρ a = q (PreTilt.untilt a) := by
    intro a
    change Ideal.Quotient.lift _ q hker (PreTilt.coeff 0 a) = _
    rw [← PreTilt.mk_untilt_eq_coeff_zero, Ideal.Quotient.lift_mk]
  refine ⟨K, inferInstance, q, ρ, hq, hρ, fun a ↦ ?_, hqp⟩
  rw [hρ, hq, dvd_iff_untilt_dvd]
  rw [sharp_pow]
  exact G.isUniformizer.isUnit.pow 2

variable {P Q : AffineUntilting p} (f : P ⟶ Q) (F : Frame Q)

/-- A linear `T` compatible with `p`-th powers modulo `ϖ ^ 2` tilts to a linear map `τ`. -/
theorem exists_tilted_linearMap (T : P.pair.powerbounded →+ Q.pair.powerbounded)
    (hT : ∀ r x, T (powerboundedMap f.original r * x) = r * T x)
    (hTp : ∀ x, PreTilt.untilt (F.ϖ ^ 2) ∣ T (x ^ p) - T x ^ p) :
    ∃ τ : IntegralRing p P.pair →+ IntegralRing p Q.pair,
      (∀ r y, τ (f.integral r * y) = r * τ y) ∧
        ∀ y, PreTilt.untilt (F.ϖ ^ 2) ∣ PreTilt.untilt (τ y) - T (PreTilt.untilt y) := by
  obtain ⟨K, _, q, ρ, hq, hρ, hρ0, hqp⟩ := exists_reduction F
  have hcomplete : IsAdicComplete (Ideal.span {F.ϖ ^ 2}) (IntegralRing p Q.pair) :=
    isAdicComplete_integralRing Q.tilt (by
      rw [sharp_pow]; exact F.isUniformizer.isUnit.pow 2) (by
      rw [sharp_pow, sq]
      exact HuberPair.isTopologicallyNilpotent_mul F.isUniformizer.nilpotent (sharp_mem _))
  have hqT : ∀ x, q (T (p * x)) = 0 := by
    intro x
    have h1 := hT p x
    rw [map_natCast] at h1
    rw [h1, map_mul, hqp, zero_mul]
  -- the congruences characterizing the tilted map
  have hex : ∀ y, ∃ a : IntegralRing p Q.pair, ∀ n,
      ρ (rt p a n) = q (T (PreTilt.untilt (p := p) (rt p y n))) := by
    intro y
    choose x z hx using fun n ↦ exists_eq_untilt_add (T (PreTilt.untilt (p := p) (rt p y n)))
    have hx' : ∀ n, ρ (x n) = q (T (PreTilt.untilt (p := p) (rt p y n))) := by
      intro n
      rw [hx n, map_add, map_mul, hqp, zero_mul, add_zero, hρ]
    obtain ⟨a, ha⟩ := exists_rt_congr (ϖ := F.ϖ ^ 2) x (fun n ↦ by
      rw [← hρ0, map_sub, map_pow, hx', hx', ← map_pow, ← map_sub, hq, ← neg_sub, dvd_neg]
      have h1 := hTp (PreTilt.untilt (p := p) (rt p y (n + 1)))
      rwa [← map_pow, rt_succ_pow] at h1)
    refine ⟨a, fun n ↦ ?_⟩
    rw [← hx', ← sub_eq_zero, ← map_sub, hρ0]
    exact ha n
  have huniq : ∀ {a b : IntegralRing p Q.pair}, (∀ n, ρ (rt p a n) = ρ (rt p b n)) → a = b := by
    intro a b h
    refine sub_eq_zero.mp (eq_zero_of_forall_dvd_rt (ϖ := F.ϖ ^ 2) fun n ↦ ?_)
    rw [← hρ0, rt_sub, map_sub, h, sub_self]
  choose τ hτ using hex
  have hsharp_add : ∀ (y z : IntegralRing p P.pair), q (T (PreTilt.untilt (y + z))) =
      q (T (PreTilt.untilt y)) + q (T (PreTilt.untilt z)) := by
    intro y z
    obtain ⟨u, hu⟩ := mk_untiltRoot_add y z 0
    have h1 : (PreTilt.untilt (y + z) : P.pair.powerbounded) =
        PreTilt.untilt y + PreTilt.untilt z + p * u := by
      rw [← hu]
      change PreTilt.untilt (y + z) = PreTilt.untilt y + PreTilt.untilt z +
        (PreTilt.untilt (y + z) - PreTilt.untilt y - PreTilt.untilt z)
      ring
    rw [h1, map_add, map_add, map_add, map_add, hqT, add_zero]
  refine ⟨
    { toFun := τ
      map_zero' := huniq fun n ↦ ?_
      map_add' := fun y z ↦ huniq fun n ↦ ?_ }, fun r y ↦ huniq fun n ↦ ?_, fun y ↦ ?_⟩
  · have h1 : rt p (0 : IntegralRing p P.pair) n = 0 := by rw [rt, iterate_map_zero]
    have h2 : rt p (0 : IntegralRing p Q.pair) n = 0 := by rw [rt, iterate_map_zero]
    have h3 := hsharp_add 0 0
    rw [add_zero, left_eq_add] at h3
    rw [hτ, h1, h2, h3, map_zero]
  · rw [hτ, rt_add, hsharp_add, rt_add, map_add, hτ, hτ]
  · change ρ (rt p (τ (f.integral r * y)) n) = ρ (rt p (r * τ y) n)
    rw [hτ, rt_mul, rt_mul, map_mul, map_mul ρ, hτ, ← map_rt, untilt_integral, hT, map_mul q, hρ]
  · rw [← hq, map_sub, ← hρ]
    have h1 := hτ y 0
    rw [rt_zero_right, rt_zero_right] at h1
    exact sub_eq_zero.mpr h1

end MathlibExt.AlgebraicGeometry.PerfectoidTiltedTrace.Internal
