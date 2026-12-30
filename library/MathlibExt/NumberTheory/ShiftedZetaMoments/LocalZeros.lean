/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.DiskDerivative
public import MathlibExt.NumberTheory.ShiftedZetaMoments.ZetaDisks

/-!
# Zeros and the logarithmic derivative near a given height

Under the Riemann hypothesis, at all heights `T / 4 ≤ v ≤ 3 * T` for sufficiently large `T`,
there are at most `C * log T` zeros with multiplicity in the closed disk about `2 + i v` of
radius `19 / 10`, for an absolute constant `C`. Subtracting their simple fractions from the
logarithmic derivative leaves a remainder of norm at most `C * log T` on the disk of radius
`7 / 4` away from the zeros. In that smaller disk, each zero contributes a negative term to the
upper bound on the real part of the negative logarithmic derivative to the right of the
critical line.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Metric Complex Filter

/-- The zeros of zeta within distance `19 / 10` of `2 + i v` all have real part `1 / 2` and
positive finite order. The number with multiplicities and the norm of the logarithmic derivative
after subtracting the indicated simple fractions off the zeros within distance `7 / 4` are at
most `H`. -/
structure LocalZeros (v H : ℝ) (Z : Finset ℂ) : Prop where
  /-- The set includes precisely the zeros in the larger closed disk. -/
  mem_iff (a : ℂ) : a ∈ Z ↔ a ∈ closedBall (2 + v * I : ℂ) (19 / 10) ∧ riemannZeta a = 0
  /-- Each zero in the disk lies on the critical line. -/
  critical (a : ℂ) : a ∈ Z → a.re = 1 / 2
  /-- All listed zeros have positive finite multiplicity. -/
  positive (a : ℂ) : a ∈ Z → 0 < analyticOrderNatAt riemannZeta a
  /-- The sum of the multiplicities is bounded by `H`. -/
  count : ((∑ a ∈ Z, analyticOrderNatAt riemannZeta a : ℕ) : ℝ) ≤ H
  /-- The simple fractions approximate the logarithmic derivative off zeros in the smaller disk. -/
  remainder (s : ℂ) : s ∈ closedBall (2 + v * I : ℂ) (7 / 4) → riemannZeta s ≠ 0 →
    ‖logDeriv riemannZeta s - ∑ a ∈ Z, (analyticOrderNatAt riemannZeta a : ℂ) / (s - a)‖ ≤ H

variable {v H : ℝ} {Z : Finset ℂ} {s : ℂ}

/-- A set satisfying `LocalZeros v H` contains every critical-line zero with ordinate
within distance one of `v`. -/
theorem LocalZeros.mem_of_near (h : LocalZeros v H Z) (hs : riemannZeta s = 0)
    (hr : s.re = 1 / 2) (hi : |s.im - v| ≤ 1) : s ∈ Z := by
  refine (h.mem_iff s).mpr ⟨?_, hs⟩
  rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
    ← normSq_eq_norm_sq, normSq_apply]
  norm_num [hr]
  nlinarith [sq_le_sq.mpr (hi.trans (le_abs_self _))]

/-- For a set satisfying `LocalZeros v H`, the negative real part of the logarithmic derivative
at a nonzero value of zeta within distance `7 / 4` of `2 + i v` is at most `H` minus the sum
of the real parts of the local simple fractions, with multiplicities. -/
theorem LocalZeros.signed (h : LocalZeros v H Z)
    (hs : s ∈ closedBall (2 + v * I : ℂ) (7 / 4)) (hn : riemannZeta s ≠ 0) :
    -(logDeriv riemannZeta s).re ≤ H -
      ∑ a ∈ Z, (analyticOrderNatAt riemannZeta a : ℝ) * (s.re - 1 / 2) / ‖s - a‖ ^ 2 := by
  have he := (abs_le.mp ((abs_re_le_norm _).trans (h.remainder _ hs hn))).1
  rw [sub_re, re_sum] at he
  have hsum : (∑ a ∈ Z, ((analyticOrderNatAt riemannZeta a : ℂ) / (s - a)).re) =
      ∑ a ∈ Z, (analyticOrderNatAt riemannZeta a : ℝ) * (s.re - 1 / 2) / ‖s - a‖ ^ 2 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    simp [div_re, h.critical a ha, normSq_eq_norm_sq]
  rw [hsum] at he
  linarith

private lemma local_growth {T u : ℝ} {N : ℕ} (hT : 1 < T) (hu : 0 < u)
    (hu' : 1 ≤ T * u) (hN : (N : ℝ) ≤ Real.log (T ^ 2 / u) / Real.log (39 / 38)) :
    (N : ℝ) ≤ 3 / Real.log (39 / 38) * Real.log T ∧
    T ^ 2 / u * 38 ^ N ≤
      Real.exp ((3 + 3 / Real.log (39 / 38) * Real.log 38) * Real.log T) := by
  have ht := zero_lt_one.trans hT
  have hu'' : T ^ 2 / u ≤ T ^ 3 := by
    rw [div_le_iff₀ hu]
    nlinarith [mul_le_mul_of_nonneg_left hu' (sq_nonneg T)]
  have hlog := Real.log_le_log (by positivity) hu''
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hn : (N : ℝ) ≤ 3 / Real.log (39 / 38) * Real.log T := by
    rw [div_mul_eq_mul_div]
    exact hN.trans (div_le_div_of_nonneg_right hlog (Real.log_nonneg (by norm_num)))
  refine ⟨hn, ?_⟩
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  linarith [mul_le_mul_of_nonneg_right hn (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 38))]

/-- Under the Riemann hypothesis an absolute constant `C > 0` suffices for
`LocalZeros v (C * log T)` simultaneously for every `T / 4 ≤ v ≤ 3 * T` when `T` is sufficiently
large. Thus both the sum of the orders in the larger disk and the remainder in the smaller disk
away from zeros are bounded by `C * log T`. -/
theorem exists_localZeros (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ v : ℝ, T / 4 ≤ v → v ≤ 3 * T →
      ∃ Z : Finset ℂ, LocalZeros v (C * Real.log T) Z := by
  let A := 3 / Real.log (39 / 38)
  let B := 3 + A * Real.log 38
  let C := 2 * B * (19 / 10) / (1 / 20) / (1 / 20)
  have hA : 0 < A := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hB : 0 < B := add_pos (by norm_num) (mul_pos hA (Real.log_pos (by norm_num)))
  obtain ⟨K, _, hK⟩ := exists_zeta_bounds (b := 2) (by norm_num)
  refine ⟨max A C, lt_max_of_lt_left hA, ?_⟩
  filter_upwards [eventually_ge_atTop 128, eventually_ge_atTop K] with T hT hTK
  intro v hv hv'
  let c : ℂ := 2 + v * I
  have hT' : 1 < T := by linarith
  have hL := Real.log_pos hT'
  have hf : AnalyticOnNhd ℂ riemannZeta (closedBall c (39 / 20)) :=
    fun _ hz => (zeta_disk_bounds hT hv hv' hz).2.2.1
  have hb : ∀ z ∈ sphere c (39 / 20), ‖riemannZeta z‖ ≤ T ^ 2 :=
    fun _ hz => (zeta_disk_bounds hT hv hv' (sphere_subset_closedBall hz)).2.2.2
  have hc' : 1 ≤ T * ‖riemannZeta c‖ :=
    (hK c (by simp [c])).1.trans (mul_le_mul_of_nonneg_right hTK (norm_nonneg _))
  have hc : riemannZeta c ≠ 0 := by
    intro h
    norm_num [h] at hc'
  have hsub : closedBall c (19 / 10) ⊆ closedBall c (39 / 20) :=
    closedBall_subset_closedBall (by norm_num)
  obtain ⟨Z, hZ, ht, hN⟩ := exists_disk_zeros (r := 19 / 10) (by norm_num)
    (by norm_num) (one_le_pow₀ hT'.le) hf hc hb
  have hm (a) (ha : a ∈ Z) := (hZ a).mp ha
  have hz (a) (ha : a ∈ Z) := hsub (hm a ha).1
  have hcrit (a) (ha : a ∈ Z) : a.re = 1 / 2 := by
    obtain ⟨hr, hn, _⟩ := zeta_disk_bounds hT hv hv' (hz a ha)
    refine rh a (hm a ha).2 ?_ hn
    rintro ⟨n, rfl⟩
    norm_num at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos (a) (ha : a ∈ Z) : 0 < analyticOrderNatAt riemannZeta a := by
    have ho := (hf a (hz a ha)).analyticOrderAt_ne_zero.mpr (hm a ha).2
    exact Nat.pos_of_ne_zero fun h => (ENat.toNat_eq_zero.mp h).elim ho (ht a ha)
  rw [show (39 / 20 : ℝ) / (19 / 10) = 39 / 38 by norm_num] at hN
  obtain ⟨hcZ, hgrowth⟩ := local_growth hT' (norm_pos_iff.mpr hc) hc' hN
  refine ⟨Z, hZ, hcrit, hpos, hcZ.trans (mul_le_mul_of_nonneg_right (le_max_left A C) hL.le),
    fun s hs hn => ?_⟩
  obtain ⟨g, hg, hgz, he⟩ := exists_remove_zeros (Z := Z) hf fun a ha => ⟨hz a ha, ht a ha⟩
  have hne (z) (hz : z ∈ ball c (19 / 10)) : g z ≠ 0 := by
    intro h
    have hz0 : riemannZeta z = 0 := by rw [he, h, mul_zero]
    exact hgz z ((hZ z).mpr ⟨ball_subset_closedBall hz, hz0⟩) h
  have hbound (z) (hz : z ∈ ball c (19 / 10)) :
      ‖g z‖ ≤ Real.exp (B * Real.log T) * ‖g c‖ := by
    have h := norm_quotient_le_of_factors (by norm_num : (0 : ℝ) < 19 / 10)
      (by norm_num) hc hb (fun a ha => (hm a ha).1) hg he (hsub (ball_subset_closedBall hz))
    rw [show (19 / 10 : ℝ) / (39 / 20 - 19 / 10) = 38 by norm_num] at h
    exact h.trans (mul_le_mul_of_nonneg_right hgrowth (norm_nonneg _))
  have hs' : s ∈ closedBall c (19 / 10 - 2 * (1 / 20)) :=
    closedBall_subset_closedBall (by norm_num : (7 / 4 : ℝ) ≤ 19 / 10 - 2 * (1 / 20)) hs
  have hs'' : s ∈ closedBall c (39 / 20) :=
    closedBall_subset_closedBall (by norm_num : (7 / 4 : ℝ) ≤ 39 / 20) hs
  rw [logDeriv_remove_zeros he (hg s hs'').differentiableAt hn, add_sub_cancel_left]
  have hd := hg.differentiableOn.mono (ball_subset_closedBall.trans hsub)
  refine (norm_logDeriv_le_of_growth (by norm_num) (mul_pos hB hL) (by norm_num)
    hd hne hbound hs').trans ?_
  calc
    _ = C * Real.log T := by unfold C; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hL.le

end MathlibExt.NumberTheory.ShiftedZetaMoments
