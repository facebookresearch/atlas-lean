/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Equichordal.Profiles
import Mathlib.Tactic

/-!
# Recovery of the geometric heights from implicit iteration

Compare the two chord identities at the next slope of the *geometric* profile. Only the
approximants need a monotonicity property. An initial bound on the error beyond a threshold
then propagates backwards by at least `1 / A` per iteration.
-/

open Filter Set Topology

namespace MathlibExt.Geometry.Equichordal.Profiles

variable (P : Profiles)

/-- The normalized chord length of signed profiles is positive. -/
public lemma length_pos : 0 < P.A := by
  rw [P.total false]
  exact add_pos (add_pos one_pos (P.mass_pos _)) (P.mass_pos _)

private lemma height_le (j s : Bool) (p : ℝ) : P.R j s p ≤ P.A := by
  have h := div_le_self P.length_pos.le (Real.one_le_sqrt.mpr
    (show (1 : ℝ) ≤ 1 + p ^ 2 by linarith [sq_nonneg p]))
  linarith [P.opposite j s p, P.pos j (!s) (-p)]

variable (r : ℕ → Bool → ℝ → ℝ)
  (pos : ∀ n j p, 0 < p → 0 < r n j p)
  (mono : ∀ n j, MonotoneOn (fun p => p * (P.A / √(1 + p ^ 2) - r n j p)) (Ioi 0))
  (step : ∀ n j p, 0 < p → let q := p + (r (n + 1) j p)⁻¹
                           r (n + 1) j p + r n (!j) q = P.A / √(1 + q ^ 2))

include pos mono step

private lemma error (n : ℕ) (j s : Bool) (p : ℝ) (hp : 0 < p) :
    let q := p + (P.R j s p)⁻¹
    |p * P.R j s p - p * r (n + 1) j p| ≤ |q * P.R (!j) s q - q * r n (!j) q| := by
  intro q
  let t := p + (r (n + 1) j p)⁻¹
  let U (x : ℝ) := x * (P.A / √(1 + x ^ 2) - r n (!j) x)
  have hr := pos (n + 1) j p hp
  have hR := P.pos j s p
  have ht : t ∈ Ioi (0 : ℝ) := add_pos hp (inv_pos.mpr hr)
  have hq : q ∈ Ioi (0 : ℝ) := add_pos hp (inv_pos.mpr hR)
  have et : U t = p * r (n + 1) j p + 1 := by
    unfold U t
    rw [← step n j p hp, add_sub_cancel_right, add_mul, inv_mul_cancel₀ hr.ne']
  have eq : U q = p * P.R j s p + 1 + (q * P.R (!j) s q - q * r n (!j) q) := by
    have h : q * P.R j s p = p * P.R j s p + 1 := by
      unfold q
      rw [add_mul, inv_mul_cancel₀ hR.ne']
    have e : P.R j s p + P.R (!j) s q = P.A / √(1 + q ^ 2) := P.step j s p
    unfold U
    rw [← e, ← h]
    ring
  rcases le_total (P.R j s p) (r (n + 1) j p) with h | h
  · have htu : U t ≤ U q := mono n (!j) ht hq (add_le_add_right
        (by simpa only [one_div] using one_div_le_one_div_of_le hR h) p)
    rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left h hp.le))]
    linarith only [htu, et, eq, le_abs_self (q * P.R (!j) s q - q * r n (!j) q)]
  · have hqu : U q ≤ U t := mono n (!j) hq ht (add_le_add_right
        (by simpa only [one_div] using one_div_le_one_div_of_le hr h) p)
    rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h hp.le))]
    linarith only [hqu, et, eq, neg_le_abs (q * P.R (!j) s q - q * r n (!j) q)]

private lemma propagate (s : Bool) (ε B : ℝ)
    (he : ∀ j p, B ≤ p → |p * P.R j s p - p * r 0 j p| < ε)
    (n : ℕ) (j : Bool) (p : ℝ) (hp : 0 < p) (hb : B ≤ p + n * P.A⁻¹) :
    |p * P.R j s p - p * r n j p| < ε := by
  induction n generalizing j p with
  | zero => exact he j p (by simpa using hb)
  | succ n ih =>
    refine (P.error r pos mono step n j s p hp).trans_lt (ih (!j) _
      (add_pos hp (inv_pos.mpr (P.pos j s p))) ?_)
    rw [Nat.cast_succ] at hb
    have h := one_div_le_one_div_of_le (P.pos j s p) (P.height_le j s p)
    simp only [one_div] at h
    linarith

/-- Suppose positive approximations on positive slopes alternate by the chord recurrence,
with the scaled complementary heights nondecreasing there at every stage and the initial
scaled heights tending to the corresponding masses at infinity. Then at each positive slope
the approximations converge to the geometric height for either choice of side. -/
public theorem recover (init : ∀ j, Tendsto (fun p => p * r 0 j p) atTop (𝓝 (P.β j)))
    (j s : Bool) (p : ℝ) (hp : 0 < p) : Tendsto (fun n => r n j p) atTop (𝓝 (P.R j s p)) := by
  have h : Tendsto (fun n => p * r n j p) atTop (𝓝 (p * P.R j s p)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have h0 (k) : ∀ᶠ x in atTop, |x * P.R k s x - x * r 0 k x| < ε := by
      have h := ((P.limit k s).sub (init k)).abs
      exact h.eventually (gt_mem_nhds (by simpa using hε))
    obtain ⟨B, hB⟩ := eventually_atTop.mp ((h0 false).and (h0 true))
    have ht : Tendsto (fun n : ℕ => p + n * P.A⁻¹) atTop atTop :=
      tendsto_atTop_add_const_left _ _
        (tendsto_natCast_atTop_atTop.atTop_mul_const (inv_pos.mpr P.length_pos))
    filter_upwards [ht.eventually (eventually_ge_atTop B)] with n hn
    rw [dist_comm, Real.dist_eq]
    have hstart (k x) (hx : B ≤ x) : |x * P.R k s x - x * r 0 k x| < ε := by
      cases k
      · exact (hB x hx).1
      · exact (hB x hx).2
    exact P.propagate r pos mono step s ε B hstart n j p hp hn
  simpa only [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul] using h.const_mul p⁻¹

end MathlibExt.Geometry.Equichordal.Profiles
