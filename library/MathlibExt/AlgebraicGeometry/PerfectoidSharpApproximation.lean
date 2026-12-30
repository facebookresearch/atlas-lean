/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.WittVector.TeichmullerSeries
public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltingMaps
public import MathlibExt.RingTheory.Perfectoid.WittValuationBound

/-!
# Approximation of elements by sharps

For an affine untilt `X`, every power-bounded element `x` can be approximated by the sharp of an
element of the integral tilt, uniformly on the adic spectrum: at every point the error is smaller
than `x`, or both elements are bounded by a prescribed power of a uniformizer.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidSharpApproximation.Internal

open TopologicalSpace WittVector
open MathlibExt.RingTheory.CompleteHuberPairModels MathlibExt.RingTheory.Perfectoid
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal
open WittUntilt.Internal WittValuationBound.Internal
open AffineAdicSpectra IntegralTiltModels AffineUntiltingGeometry PerfectoidIntegralTilt.Internal
open PerfectoidUntiltModel.Internal PerfectoidUntiltingMaps.Internal

variable {p : ℕ} [hp : Fact p.Prime] {X : AffineUntilting p}

/-- The valuation on the ring of `X` attached to a point of its adic spectrum. -/
abbrev value (v : X.pair.toHuberPair.Space) :
    Valuation X.pair.ring (@ValuativeRel.ValueGroupWithZero X.pair.ring _ v.1.relation) :=
  @ValuativeRel.valuation X.pair.ring _ v.1.relation

/-- The value on the integral tilt at the tilt of a point. -/
private def tiltValue (v : X.pair.toHuberPair.Space) :
    Valuation (IntegralRing p X.pair)
      (@ValuativeRel.ValueGroupWithZero X.tilt.pair.ring _
        (X.points.homeomorph v).1.relation) :=
  (@ValuativeRel.valuation X.tilt.pair.ring _ (X.points.homeomorph v).1.relation).comap
    (TiltModel.integralMap p X.pair X.tilt)

private theorem tiltValue_le_iff (v : X.pair.toHuberPair.Space) (a b : IntegralRing p X.pair) :
    tiltValue v a ≤ tiltValue v b ↔ value v (sharp p X.pair a) ≤ value v (sharp p X.pair b) := by
  let := v.1.relation
  let := (X.points.homeomorph v).1.relation
  exact (ValuativeRel.valuation X.tilt.pair.ring).vle_iff_le.symm.trans
    ((X.points.comparison v a b).trans (value v).vle_iff_le)

private theorem tiltValue_le_one_iff (v : X.pair.toHuberPair.Space) (a : IntegralRing p X.pair) :
    tiltValue v a ≤ 1 ↔ value v (sharp p X.pair a) ≤ 1 := by
  have := tiltValue_le_iff v a 1
  rwa [map_one, sharp_one, map_one] at this

private theorem tiltValue_ne_zero_iff (v : X.pair.toHuberPair.Space) (a : IntegralRing p X.pair) :
    tiltValue v a ≠ 0 ↔ value v (sharp p X.pair a) ≠ 0 := by
  have := tiltValue_le_iff v a 0
  rw [map_zero, sharp_zero, map_zero, le_zero_iff, le_zero_iff] at this
  exact this.not

/-- An element of the plus subring has value at most `1` at every point. -/
theorem value_le_one_of_mem_plus (v : X.pair.toHuberPair.Space) {x : X.pair.ring}
    (hx : x ∈ X.pair.plus) : value v x ≤ 1 :=
  let := v.1.relation
  (value v).vle_one_iff.mp (v.2.2 x hx)

private theorem value_le_one_of_isTopologicallyNilpotent (v : X.pair.toHuberPair.Space)
    {x : X.pair.ring} (hx : IsTopologicallyNilpotent x) : value v x ≤ 1 :=
  value_le_one_of_mem_plus v (HuberPair.mem_plus_of_isTopologicallyNilpotent hx)

private theorem isOpen_value_lt (v : X.pair.toHuberPair.Space) (b : X.pair.ring) :
    IsOpen {a | value v a < value v b} := by
  let := v.1.relation
  simpa only [← (value v).vlt_iff_lt] using v.2.1 b

private theorem symm_pow_eq_rt {A : Type*} [CommRing A] [CharP A p] [PerfectRing A p] (a : A)
    (n : ℕ) : ((frobeniusEquiv A p).symm ^ n) a = rt p a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', RingAut.mul_apply, ih, rt, rt, Function.iterate_succ_apply']

/-- Let `c` be an element of the integral tilt with nonzero value at a point. If the `i`-th
coefficient of a Witt vector is bounded there by the `p ^ i`-th power of the value of `c` for every
`i`, then its image under Fontaine's map has value at most that of the sharp of `c`. -/
private theorem value_theta_le (v : X.pair.toHuberPair.Space) {c : IntegralRing p X.pair}
    (hc : tiltValue v c ≠ 0) {w : WittVector p (IntegralRing p X.pair)}
    (hw : IsBoundedBy (tiltValue v) (tiltValue v c) w) :
    value v (fontaineTheta X.pair.powerbounded p w : X.pair.powerbounded) ≤
      value v (sharp p X.pair c) := by
  have hc' := (tiltValue_ne_zero_iff v c).mp hc
  have hU : {a | value v a < value v (sharp p X.pair c)} ∈ nhds (0 : X.pair.ring) :=
    (isOpen_value_lt v _).mem_nhds (by
      change value v 0 < _
      rw [map_zero]
      exact zero_lt_iff.mpr hc')
  obtain ⟨n, hn⟩ := HuberPair.exists_pow_mul_subset X.pair.p_nilpotent hU
  obtain ⟨r, hr⟩ := dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff w n
  have h1 : w =
      ∑ i ∈ Finset.Iic n, teichmuller p (rt p (w.coeff i) i) * p ^ i + p ^ (n + 1) * r := by
    rw [← hr]
    simp only [symm_pow_eq_rt]
    ring
  have h2 : ((fontaineTheta X.pair.powerbounded p w : X.pair.powerbounded) : X.pair.ring) =
      ∑ i ∈ Finset.Iic n, sharp p X.pair (rt p (w.coeff i) i) * (p : X.pair.ring) ^ i +
        (p : X.pair.ring) ^ n *
          ((p * fontaineTheta X.pair.powerbounded p r : X.pair.powerbounded) : X.pair.ring) := by
    have h3 := congrArg (fun x ↦ X.pair.powerbounded.subtype
      (fontaineTheta X.pair.powerbounded p x)) h1
    simp only [map_add, map_mul, map_pow, map_sum, map_natCast, fontaineTheta_teichmuller] at h3
    refine h3.trans ?_
    congr 1
    change (p : X.pair.ring) ^ (n + 1) * _ = (p : X.pair.ring) ^ n * ((p : X.pair.ring) * _)
    rw [pow_succ, mul_assoc]
    rfl
  rw [h2]
  refine (value v).map_add_le ((value v).map_sum_le fun i _ ↦ ?_) (hn _ (Subtype.prop _)).le
  have h4 : value v (sharp p X.pair (rt p (w.coeff i) i)) ≤ value v (sharp p X.pair c) := by
    rw [← tiltValue_le_iff]
    refine (pow_le_pow_iff_left₀ zero_le zero_le (pow_ne_zero i hp.out.ne_zero)).mp ?_
    rw [← map_pow, rt_pow]
    exact hw i
  rw [map_mul, map_pow]
  calc _ ≤ value v (sharp p X.pair c) * 1 := mul_le_mul' h4
        (pow_le_one' (value_le_one_of_isTopologicallyNilpotent v X.pair.p_nilpotent) i)
    _ = _ := mul_one _

/-- Over a ring of characteristic `p`, if `[a] + p u` is bounded by the value of an element `c` of
nonzero value, then so are `a` and `u`. -/
private theorem isBoundedBy_of_teichmuller_add {A : Type*} [CommRing A] [CharP A p] {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] {ν : Valuation A Γ} {c a : A} (hc : ν c ≠ 0)
    {u : WittVector p A}
    (h : IsBoundedBy ν (ν c) (teichmuller p a + (p : WittVector p A) * u)) :
    ν a ≤ ν c ∧ IsBoundedBy ν (ν c) u := by
  have h0 : ν a ≤ ν c := by
    have h1 := h 0
    have h2 : (teichmuller p a + (p : WittVector p A) * u).coeff 0 = a := by
      change constantCoeff (teichmuller p a + (p : WittVector p A) * u) = a
      rw [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero,
        constantCoeff_apply, teichmuller_coeff_zero]
    rwa [h2, pow_zero, pow_one] at h1
  refine ⟨h0, fun i ↦ ?_⟩
  have h1 := (h.sub hc (isBoundedBy_teichmuller h0)) (i + 1)
  have h2 : teichmuller p a + (p : WittVector p A) * u - teichmuller p a = u * p := by ring
  rw [h2, mul_charP_coeff_succ, map_pow, pow_succ, pow_mul] at h1
  exact (pow_le_pow_iff_left₀ zero_le zero_le hp.out.ne_zero).mp h1

variable (F : Frame X)

/-- The coefficients of a multiple of `[ϖ]` have value at most `1`. -/
private theorem tiltValue_coeff_teichmuller_mul_le (v : X.pair.toHuberPair.Space)
    (w : WittVector p (IntegralRing p X.pair)) (i : ℕ) :
    tiltValue v ((teichmuller p F.ϖ * w).coeff i) ≤ 1 := by
  rw [tiltValue_le_one_iff, teichmuller_mul_coeff, sharp_mul, sharp_pow]
  refine value_le_one_of_isTopologicallyNilpotent v
    (HuberPair.isTopologicallyNilpotent_mul ?_ (sharp_mem _))
  obtain ⟨k, hk⟩ : ∃ k, p ^ i = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (pow_ne_zero i hp.out.ne_zero)
  rw [hk, pow_succ']
  exact HuberPair.isTopologicallyNilpotent_mul F.isUniformizer.nilpotent (pow_mem (sharp_mem _) k)

/-- The sharp of the uniformizer has nonzero value at every point. -/
theorem value_sharp_ϖ_ne_zero (v : X.pair.toHuberPair.Space) :
    value v (sharp p X.pair F.ϖ) ≠ 0 := by
  obtain ⟨u, hu⟩ := F.isUniformizer.isUnit
  rw [← hu]
  exact (u.isUnit.map (value v)).ne_zero

/-- The sharp of the uniformizer has value less than `1` at every point. -/
theorem value_sharp_ϖ_lt_one (v : X.pair.toHuberPair.Space) :
    value v (sharp p X.pair F.ϖ) < 1 := by
  -- some power of the uniformizer has value smaller than `1`
  have hU : {a | value v a < value v 1} ∈ nhds (0 : X.pair.ring) :=
    (isOpen_value_lt v 1).mem_nhds (by
      change value v 0 < value v 1
      rw [map_zero, map_one]
      exact zero_lt_one)
  obtain ⟨n, hn⟩ := (Filter.Tendsto.eventually F.isUniformizer.nilpotent hU).exists
  have h1 : value v (sharp p X.pair F.ϖ) ^ n < 1 := by
    have : value v (sharp p X.pair F.ϖ ^ n) < value v 1 := hn
    rwa [map_pow, map_one] at this
  by_contra h
  exact absurd h1 (not_lt.mpr (one_le_pow₀ (not_lt.mp h)))

/-- Let `π` be the sharp of the uniformizer `ϖ`. For every power-bounded element `x` and every `k`
there is a Witt vector `w` with image `x` under Fontaine's map such that, at every point and for
every `m`, `[ϖ] ^ m * w` is bounded by the value of each element `c` of the integral tilt with
nonzero value for which the sharp of `c` has value at least that of `π ^ m * x` and its product with
`π` has value at least that of `π ^ (m + k)`. -/
private theorem exists_presentation (x : X.pair.powerbounded) (k : ℕ) :
    ∃ w : WittVector p (IntegralRing p X.pair),
      fontaineTheta X.pair.powerbounded p w = x ∧
      ∀ (v : X.pair.toHuberPair.Space) (c : IntegralRing p X.pair) (m : ℕ), tiltValue v c ≠ 0 →
        value v (sharp p X.pair F.ϖ ^ m * x) ≤ value v (sharp p X.pair c) →
        value v (sharp p X.pair F.ϖ ^ (m + k)) ≤
          value v (sharp p X.pair F.ϖ * sharp p X.pair c) →
        IsBoundedBy (tiltValue v) (tiltValue v c) (teichmuller p F.ϖ ^ m * w) := by
  induction k with
  | zero =>
    obtain ⟨w, hw⟩ := surjective_fontaineTheta X.pair.frobenius_surjective x
    refine ⟨w, hw, fun v c m hc _ h2 i ↦ ?_⟩
    rw [← map_pow, teichmuller_mul_coeff]
    have h3 : tiltValue v (F.ϖ ^ m * rt p (w.coeff i) i) ≤ tiltValue v c := by
      rw [tiltValue_le_iff, sharp_mul, sharp_pow, map_mul]
      rw [add_zero, map_mul] at h2
      calc value v (sharp p X.pair F.ϖ ^ m) * value v (sharp p X.pair (rt p (w.coeff i) i))
          ≤ value v (sharp p X.pair F.ϖ) * value v (sharp p X.pair c) *
              value v (sharp p X.pair (rt p (w.coeff i) i)) := mul_le_mul' h2 le_rfl
        _ = value v (sharp p X.pair c) *
              value v (sharp p X.pair F.ϖ * sharp p X.pair (rt p (w.coeff i) i)) := by
            rw [map_mul, mul_comm (value v (sharp p X.pair F.ϖ)), mul_assoc]
        _ ≤ value v (sharp p X.pair c) * 1 := mul_le_mul' le_rfl
            (value_le_one_of_isTopologicallyNilpotent v
              (HuberPair.isTopologicallyNilpotent_mul F.isUniformizer.nilpotent (sharp_mem _)))
        _ = _ := mul_one _
    have h4 := pow_le_pow_left₀ zero_le h3 (p ^ i)
    rwa [← map_pow, mul_pow, rt_pow] at h4
  | succ k ih =>
    obtain ⟨w, hw, hb⟩ := ih
    obtain ⟨w', hw'⟩ := exists_eq_teichmuller_add w
    have hθ : (p : X.pair.powerbounded) = -fontaineTheta X.pair.powerbounded p
        (teichmuller p F.ϖ * (teichmuller p F.ϖ * F.z)) := by
      have := F.theta_ξ
      rw [F.ξ_eq, map_add, map_natCast] at this
      rw [eq_neg_iff_add_eq_zero, ← mul_assoc, ← sq]
      exact this
    refine ⟨teichmuller p (w.coeff 0) -
      teichmuller p F.ϖ * (teichmuller p F.ϖ * F.z) * w', ?_, fun v c m hc h1 h2 ↦ ?_⟩
    · have h1 := congrArg (fontaineTheta X.pair.powerbounded p) hw'
      rw [map_add, map_mul, map_natCast, hθ] at h1
      rw [← hw, h1, map_sub, map_mul]
      ring
    · have h3 : IsBoundedBy (tiltValue v) (tiltValue v c) (teichmuller p F.ϖ ^ (m + 1) * w) := by
        refine hb v c (m + 1) hc ?_ (by rwa [add_right_comm, add_assoc])
        rw [pow_succ', mul_assoc, map_mul]
        exact (mul_le_of_le_one_left' (value_sharp_ϖ_lt_one F v).le).trans h1
      have h4 : teichmuller p F.ϖ ^ (m + 1) * w = teichmuller p (F.ϖ ^ (m + 1) * w.coeff 0) +
          p * (teichmuller p F.ϖ ^ (m + 1) * w') := by
        nth_rewrite 1 [hw']
        rw [map_mul, map_pow]
        ring
      rw [h4] at h3
      have h5 := (isBoundedBy_of_teichmuller_add hc h3).2
      have h6 := h5.mul hc (z := teichmuller p F.ϖ * F.z)
        (tiltValue_coeff_teichmuller_mul_le F v F.z)
      have h7 : tiltValue v (F.ϖ ^ m * w.coeff 0) ≤ tiltValue v c := by
        rw [tiltValue_le_iff, sharp_mul, sharp_pow]
        have h8 : (PreTilt.untilt (w.coeff 0) : X.pair.powerbounded) = x +
            fontaineTheta X.pair.powerbounded p
              (teichmuller p F.ϖ * (teichmuller p F.ϖ * F.z)) *
              fontaineTheta X.pair.powerbounded p w' := by
          rw [← hw]
          nth_rewrite 2 [hw']
          rw [map_add, map_mul, map_natCast, hθ, fontaineTheta_teichmuller]
          ring
        have h9 : sharp p X.pair F.ϖ ^ m * sharp p X.pair (w.coeff 0) =
            sharp p X.pair F.ϖ ^ m * x + (fontaineTheta X.pair.powerbounded p
              (teichmuller p F.ϖ * F.z * (teichmuller p F.ϖ ^ (m + 1) * w')) :
                X.pair.powerbounded) := by
          have h10 : (PreTilt.untilt F.ϖ : X.pair.powerbounded) ^ m *
              PreTilt.untilt (w.coeff 0) = PreTilt.untilt F.ϖ ^ m * x +
                fontaineTheta X.pair.powerbounded p
                  (teichmuller p F.ϖ * F.z * (teichmuller p F.ϖ ^ (m + 1) * w')) := by
            rw [h8]
            simp only [map_mul, map_pow, fontaineTheta_teichmuller]
            ring
          exact congrArg Subtype.val h10
        rw [h9]
        exact (value v).map_add_le h1 (value_theta_le v hc h6)
      have h11 : teichmuller p F.ϖ ^ m * (teichmuller p (w.coeff 0) -
          teichmuller p F.ϖ * (teichmuller p F.ϖ * F.z) * w') =
          teichmuller p (F.ϖ ^ m * w.coeff 0) -
            teichmuller p F.ϖ * F.z * (teichmuller p F.ϖ ^ (m + 1) * w') := by
        rw [map_mul, map_pow]
        ring
      rw [h11]
      exact (isBoundedBy_teichmuller h7).sub hc h6

/-- Some sharp differs from `x` at each point by less than `|x|`, or both are at most `|ϖ♯| ^ M`. -/
theorem exists_sharp_approximation (x : X.pair.powerbounded) (M : ℕ) :
    ∃ g : IntegralRing p X.pair, ∀ v : X.pair.toHuberPair.Space,
      value v (x - sharp p X.pair g) < value v x ∨
        (value v x ≤ value v (sharp p X.pair F.ϖ) ^ M ∧
          value v (sharp p X.pair g) ≤ value v (sharp p X.pair F.ϖ) ^ M) := by
  obtain ⟨w, hw, hb⟩ := exists_presentation F x (M + 1)
  refine ⟨w.coeff 0, fun v ↦ ?_⟩
  set π := sharp p X.pair F.ϖ with hπ
  have hπ0 : 0 < value v π := zero_lt_iff.mpr (value_sharp_ϖ_ne_zero F v)
  have hπ1 : value v π < 1 := value_sharp_ϖ_lt_one F v
  obtain ⟨w', hw'⟩ := exists_eq_teichmuller_add w
  have hθ : (p : X.pair.powerbounded) = -fontaineTheta X.pair.powerbounded p
      (teichmuller p F.ϖ * (teichmuller p F.ϖ * F.z)) := by
    have := F.theta_ξ
    rw [F.ξ_eq, map_add, map_natCast] at this
    rw [eq_neg_iff_add_eq_zero, ← mul_assoc, ← sq]
    exact this
  -- the error estimate for an upper bound which is a power of the uniformizer
  have key : ∀ j, j ≤ M + 1 → value v (π * x) ≤ value v π ^ j →
      value v (x - sharp p X.pair (w.coeff 0)) ≤ value v π ^ j := by
    intro j hj hx
    have hc : tiltValue v (F.ϖ ^ j) ≠ 0 := by
      rw [tiltValue_ne_zero_iff, sharp_pow, map_pow]
      exact pow_ne_zero _ (value_sharp_ϖ_ne_zero F v)
    have h1 := hb v (F.ϖ ^ j) 1 hc (by rwa [pow_one, sharp_pow, map_pow]) (by
      rw [sharp_pow, map_pow, map_mul, map_pow, pow_add, pow_one]
      exact mul_le_mul' le_rfl (pow_le_pow_of_le_one zero_le hπ1.le hj))
    have h2 : teichmuller p F.ϖ ^ 1 * w = teichmuller p (F.ϖ * w.coeff 0) +
        p * (teichmuller p F.ϖ * w') := by
      nth_rewrite 1 [hw']
      rw [map_mul]
      ring
    rw [h2] at h1
    have h3 := (isBoundedBy_of_teichmuller_add hc h1).2.mul hc (z := teichmuller p F.ϖ * F.z)
      (tiltValue_coeff_teichmuller_mul_le F v F.z)
    have h4 := value_theta_le v hc h3
    have h5 : (x : X.pair.ring) - sharp p X.pair (w.coeff 0) =
        -(fontaineTheta X.pair.powerbounded p
          (teichmuller p F.ϖ * F.z * (teichmuller p F.ϖ * w')) : X.pair.powerbounded) := by
      have h6 : x - PreTilt.untilt (w.coeff 0) = -fontaineTheta X.pair.powerbounded p
          (teichmuller p F.ϖ * F.z * (teichmuller p F.ϖ * w')) := by
        rw [← hw]
        nth_rewrite 1 [hw']
        rw [map_add, map_mul, map_natCast, hθ, fontaineTheta_teichmuller]
        simp only [map_mul]
        ring
      exact congrArg Subtype.val h6
    rw [h5, Valuation.map_neg]
    rwa [sharp_pow, map_pow] at h4
  have h0 : value v (π * x) ≤ value v π ^ 0 := by
    rw [pow_zero]
    exact value_le_one_of_isTopologicallyNilpotent v
      (HuberPair.isTopologicallyNilpotent_mul F.isUniformizer.nilpotent x.2)
  by_cases hM : value v (π * x) ≤ value v π ^ (M + 1)
  · right
    have h1 : value v x ≤ value v π ^ M := by
      rw [map_mul, pow_succ'] at hM
      exact (mul_le_mul_iff_right₀ hπ0).mp hM
    refine ⟨h1, ?_⟩
    have h2 : sharp p X.pair (w.coeff 0) = x - (x - sharp p X.pair (w.coeff 0)) := by ring
    rw [h2]
    exact (value v).map_sub_le h1 ((key _ le_rfl hM).trans
      (pow_le_pow_of_le_one zero_le hπ1.le M.le_succ))
  · left
    -- the largest power of the uniformizer bounding `π * x`
    obtain ⟨j, hj, hj1, hj2⟩ : ∃ j ≤ M, value v (π * x) ≤ value v π ^ j ∧
        value v π ^ (j + 1) < value v (π * x) := by
      by_contra hne
      push Not at hne
      have : ∀ j, j ≤ M + 1 → value v (π * x) ≤ value v π ^ j := by
        intro j
        induction j with
        | zero => exact fun _ ↦ h0
        | succ j ih => exact fun hj ↦ hne j (by omega) (ih (by omega))
      exact hM (this _ le_rfl)
    have h1 := key j (by omega) hj1
    rw [map_mul, pow_succ'] at hj2
    exact h1.trans_lt ((mul_lt_mul_iff_right₀ hπ0).mp hj2)

end MathlibExt.AlgebraicGeometry.PerfectoidSharpApproximation.Internal
