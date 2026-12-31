/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EquivariantPeriod.Flow
public import MathlibExt.Dynamics.EquivariantPeriod.Scale
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Ordering the amplitudes of nested orbits

For positive indices and a nonzero initial point with `U > 0`, each global solution
crosses every ray.
The inverse scale determines the radius on each ray from the conserved amplitude.
A continuous function on the whole plane then distinguishes the component inside
the outer orbit, including when the comparison region meets `U = 0`.
-/

open MathlibExt.Dynamics.EquivariantCenterPeriodFunctionAMR46Problem0016Wanted

namespace MathlibExt.Dynamics.EquivariantPeriod

variable {n k : ℕ}

-- Subtracting t/2 leaves a strictly increasing phase on the entire time axis.
private lemma phase_surjective {θ : ℝ → ℝ} {v : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt θ (v t) t) (hv : ∀ t, 1 / 2 < v t) :
    Function.Surjective θ := by
  let f (t : ℝ) := θ t - (1 / 2) * t
  have hf : StrictMono f := by
    apply strictMono_of_deriv_pos
    intro t
    have h : HasDerivAt f (v t - (1 / 2) * 1) t :=
      (hd t).sub ((hasDerivAt_id' t).const_mul _)
    rw [h.deriv, mul_one]
    exact sub_pos.mpr (hv t)
  have hc : Continuous θ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  intro y
  let r := 2 * |y - θ 0|
  have hr : 0 ≤ r := mul_nonneg zero_le_two (abs_nonneg _)
  have hl := hf.monotone (neg_nonpos.mpr hr)
  have hu := hf.monotone hr
  dsimp only [f, r] at hl hu
  refine intermediate_value_univ (-r) r hc ?_
  dsimp only [Set.mem_Icc, r]
  constructor
  · linarith only [hl, neg_le_abs (y - θ 0)]
  · linarith only [hu, le_abs_self (y - θ 0)]

private lemma level_eq (hn : 0 < n) (hk : 0 < k) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : (u - 1) / u ^ (1 - a n k) = (v - 1) / v ^ (1 - a n k)) : u = v := by
  have h1 : a n k < 1 := by linarith only [a_lt_half hn hk]
  have hc (s : ℝ) (hs : 0 < s) : tau (a n k) ((s - 1) / s ^ (1 - a n k)) = s - 1 := by
    have he : 1 + (s - 1) = s := by linarith
    simpa only [he] using tau_cancel (a_pos hn hk) h1 (t := s - 1) (by rwa [he])
  have ht := congrArg (tau (a n k)) h
  rw [hc u hu, hc v hv] at ht
  linarith only [ht]

-- Match the ray of w at a real time. The positive level and then the radius
-- are forced by the two identities from the phase representation.
private lemma mem_orbit_of_amplitude_eq {z w : ℂ} {T : ℝ} (hn : 0 < n) (hk : 0 < k)
    (hz : z ∈ periodAnnulus n k) (hT : HasPeriod n k z T) (hw : 0 < U n k w)
    (hA : A n k w = A n k z) : w ∈ orbit n k z := by
  obtain ⟨_, x, hx, h0, _, _⟩ := hT
  obtain ⟨θ, hθ⟩ := exists_phase hn hk hx h0 hz.2 (U_pos_of_mem_periodAnnulus hn hk hz)
  have hs : Function.Surjective θ := by
    refine phase_surjective (fun t => (hθ t).1) ?_
    intro t
    linarith only [a_lt_half hn hk, mul_pos (a_pos hn hk) (hθ t).2.2.1]
  obtain ⟨t, ht⟩ := hs (Complex.arg w)
  obtain ⟨_, hxθ, hu, hr, he⟩ := hθ t
  rw [ht] at hxθ he
  have hwθ : w = (‖w‖ : ℂ) * Complex.exp (↑(Complex.arg w) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I w).symm
  have hw' := sin_eq hn hk hw hwθ
  rw [hA] at hw'
  have hU := level_eq hn hk hu hw (he.trans hw'.symm)
  have hpow : ‖x t‖ ^ m n k = ‖w‖ ^ m n k := by
    rw [hr, amplitude_eq hn hk hw, hA, hU]
  have hm : 0 < m n k := add_pos (mul_pos zero_lt_two hn) hk
  have hnorm := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm.ne').mp hpow
  refine ⟨x, hx, h0, t, ?_⟩
  rw [hxθ, hnorm, ← hwθ]

/-- For positive indices, two points of the period annulus have strictly ordered
amplitudes if the first lies in the component of the complement of the second orbit
containing the origin and the second point has least positive period `T₂`. -/
public lemma amplitude_lt_of_inside {n k : ℕ} {z₁ z₂ : ℂ} {T₂ : ℝ}
    (hn : 0 < n) (hk : 0 < k) (h₁ : z₁ ∈ periodAnnulus n k)
    (h₂ : z₂ ∈ periodAnnulus n k) (h : z₁ ∈ connectedComponentIn (orbit n k z₂)ᶜ 0)
    (hT : HasPeriod n k z₂ T₂) : A n k z₁ < A n k z₂ := by
  have ha := a_pos hn hk
  have hb : 0 < 1 - a n k := by linarith only [a_lt_half hn hk]
  have hm : 0 < m n k := add_pos (mul_pos zero_lt_two hn) hk
  have hu₁ := U_pos_of_mem_periodAnnulus hn hk h₁
  have hu₂ := U_pos_of_mem_periodAnnulus hn hk h₂
  have hA := A_pos hn hk h₂.2 hu₂
  let D (w : ℂ) := ‖w‖ ^ m n k - a n k * A n k z₂ * (max (U n k w) 0) ^ (1 - a n k)
  have hc : Continuous D := (continuous_norm.pow _).sub (continuous_const.mul
    (((continuous_U n k).max continuous_const).rpow_const (fun _ => Or.inr hb.le)))
  have hneg : D 0 < 0 := by
    rw [show D 0 = 0 - a n k * A n k z₂ by
      simp [D, zero_pow hm.ne', U_zero n hk]]
    exact sub_neg.mpr (mul_pos ha hA)
  have hzero : (0 : ℂ) ∈ connectedComponentIn (orbit n k z₂)ᶜ 0 :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨z₁, h⟩)
  have hD : D z₁ < 0 := by
    apply lt_of_not_ge
    intro hge
    obtain ⟨w, hw, he⟩ := isPreconnected_connectedComponentIn.intermediate_value hzero h
      hc.continuousOn (show (0 : ℝ) ∈ Set.Icc (D 0) (D z₁) from ⟨hneg.le, hge⟩)
    apply connectedComponentIn_subset (orbit n k z₂)ᶜ 0 hw
    have heq : ‖w‖ ^ m n k = a n k * A n k z₂ * (max (U n k w) 0) ^ (1 - a n k) :=
      sub_eq_zero.mp he
    have hu : 0 < U n k w := by
      apply lt_of_not_ge
      intro hle
      rw [max_eq_right hle, Real.zero_rpow hb.ne', mul_zero] at heq
      have hw0 : w = 0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero heq)
      rw [hw0, U_zero n hk] at hle
      exact not_le_of_gt zero_lt_one hle
    rw [max_eq_left hu.le, amplitude_eq hn hk hu] at heq
    exact mem_orbit_of_amplitude_eq hn hk h₂ hT hu
      (mul_left_cancel₀ ha.ne' (mul_right_cancel₀ (Real.rpow_pos_of_pos hu _).ne' heq))
  unfold D at hD
  rw [max_eq_left hu₁.le, amplitude_eq hn hk hu₁] at hD
  exact lt_of_mul_lt_mul_left
    (lt_of_mul_lt_mul_right (sub_neg.mp hD) (Real.rpow_pos_of_pos hu₁ _).le) ha.le

end MathlibExt.Dynamics.EquivariantPeriod
