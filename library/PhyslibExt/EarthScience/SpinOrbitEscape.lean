/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module


public import PhyslibExt.EarthScience.SpinOrbitTurn
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permanent escape after a spin–orbit return

Above the return threshold with sufficient margin, the angle is unbounded below.

## i. Overview

A negative velocity on returning to the incoming section does not by
itself settle the infinite-time question. Measure the angle downhill from
each section. A comparison curve for the kinetic energy gives a strictly
positive lower bound on the speed until the next section. Iterating this
argument produces arbitrarily negative unwrapped angles.

## ii. Key results

* `EarthScience.SpinOrbit.Crossing.escapes` rules out eventual trapping above
  the round-trip loss threshold.

## iii. Table of contents

* A. A lower barrier for downhill motion
* B. Crossing one period
* C. Iteration over all periods

## iv. References

* ATLAS, *Goldreich–Peale spin–orbit resonance capture probability theorem*,
  boundedness of the unwrapped angle in the averaged equation.
-/

namespace EarthScience.SpinOrbit

open Real Set Filter
open scoped Topology

variable {q b d r s : ℝ} {x v : ℝ → ℝ}

/-! ## A. A lower barrier for downhill motion -/

/-- A lower bound for the correction to separatrix kinetic energy, given
by the work of the constant torque minus a bound on drag losses. -/
private noncomputable def barrier (q b r y : ℝ) : ℝ :=
  b * ((q - r) * y - 1 + cos y)

private lemma barrier_nonneg (hq : 0 < q) (hb : 0 < b) (w : Interior q b d r)
    (hs : 2 + r ≤ π * (q - r)) {y : ℝ} (hy : y ∈ Icc 0 π) :
    0 ≤ sin y ^ 2 / 2 + barrier q b r y := by
  have hr := w.hr
  unfold barrier
  rcases le_total y (π / 2) with hleft | hright
  · have hqr : 2 / π ≤ q - r := by
      rw [div_le_iff₀ pi_pos]
      linarith
    have hcos := one_sub_mul_le_cos hy.1 hleft
    exact add_nonneg (by positivity)
      (mul_nonneg hb.le (by linarith [mul_le_mul_of_nonneg_right hqr hy.1]))
  · have hdist : π - y ≤ π / 2 * sin y := by
      have hm := mul_le_sin (sub_nonneg.mpr hy.2) (show π - y ≤ π / 2 by linarith)
      rw [sin_pi_sub] at hm
      calc
        _ = π / 2 * (2 / π * (π - y)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
    have htilt : b * q ^ 2 * π ^ 2 ≤ 8 * r := by
      apply le_trans _ w.tilt
      have hh : q ^ 2 ≤ (q + 2) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hb.le) (sq_nonneg _)
    have hsin := sq_nonneg (sin y - b * q * π / 2)
    have h₁ := mul_le_mul_of_nonneg_left hdist (mul_nonneg hb.le hq.le)
    have h₂ := mul_le_mul_of_nonneg_left htilt hb.le
    have h₃ := mul_le_mul_of_nonneg_left hs hb.le
    have h₄ := mul_le_mul_of_nonneg_left (neg_one_le_cos y) hb.le
    have h₅ := mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hb.le hr.le)
    linarith only [hsin, h₁, h₂, h₃, h₄, h₅]

private lemma barrier_upper (hq : 0 < q) (hb : 0 < b) (w : Interior q b d r)
    {y : ℝ} (hy : y ∈ Icc 0 π) : 2 * (barrier q b r y + b) < r ^ 2 := by
  unfold barrier
  linarith only [w.weak, hb, mul_le_mul_of_nonneg_left (cos_le_one y) hb.le,
    mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hb.le hq.le),
    mul_nonneg (mul_nonneg hb.le w.hr.le) hy.1]

/-! ## B. Crossing one period -/

/-- Kinetic energy in excess of the lower comparison curve. -/
private noncomputable def excess (q b r : ℝ) (y u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (u t ^ 2 - sin (y t) ^ 2) / 2 - barrier q b r (y t)

private lemma excess_deriv {y u : ℝ → ℝ} (dy : ∀ t, HasDerivAt y (u t) t)
    (du : ∀ t, HasDerivAt u (sin (y t) * cos (y t) + b * q - b * u t) t)
    (r t : ℝ) : HasDerivAt (excess q b r y u) (b * u t * (sin (y t) + r - u t)) t := by
  have h₁ := (((du t).pow 2).fun_sub ((dy t).sin.pow 2)).div_const 2
  have h₂ := ((((dy t).const_mul (q - r)).sub_const 1).fun_add (dy t).cos).const_mul b
  refine (h₁.fun_sub h₂).congr_deriv ?_
  ring

-- A small positive buffer is retained at the lower barrier. This gives
-- nonzero speed even at the original section and excludes infinite delay.
private lemma one_period (hq : 0 < q) (hb : 0 < b) (w : Interior q b d r)
    (hs : 2 + r ≤ π * (q - r)) {y u : ℝ → ℝ} (dy : ∀ t, HasDerivAt y (u t) t)
    (du : ∀ t, HasDerivAt u (sin (y t) * cos (y t) + b * q - b * u t) t)
    (hy : y s = 0) (hu : 0 < u s) : ∃ t ≥ s, y t = π ∧ 0 < u t := by
  let η := min b (u s ^ 2 / 2)
  have hη : 0 < η := lt_min hb (by positivity)
  have hηb : η ≤ b := min_le_left _ _
  let P (t : ℝ) := y t ∈ Icc 0 π ∧ 0 ≤ u t ∧ η ≤ excess q b r y u t
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun t => (dy t).continuousAt
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
  have cf : Continuous (excess q b r y u) :=
    continuous_iff_continuousAt.mpr fun t => (excess_deriv dy du r t).continuousAt
  have hc : IsClosed {t | P t} :=
    (isClosed_Icc.preimage cy).inter ((isClosed_le continuous_const cu).inter
      (isClosed_le continuous_const cf))
  have hstart : P s := by
    refine ⟨by rw [hy]; exact ⟨le_rfl, pi_pos.le⟩, hu.le, ?_⟩
    simp [η, excess, barrier, hy]
  have hspeed (t : ℝ) (ht : P t) : √(2 * η) ≤ u t := by
    obtain ⟨hyt, hut, he⟩ := ht
    unfold excess at he
    exact sqrt_le_iff.mpr ⟨hut, by linarith [barrier_nonneg hq hb w hs hyt]⟩
  have hsqrt := sqrt_pos.mpr (mul_pos two_pos hη)
  by_contra hnone
  have hall : ∀ t ≥ s, P t := by
    apply propagate hc hstart
    intro t ht hp
    have hpt := hp t (right_mem_Icc.mpr ht)
    have hpos := hsqrt.trans_le (hspeed t hpt)
    obtain ⟨hyt, _, he⟩ := hpt
    have hlt : y t < π := hyt.2.lt_of_ne fun heq => hnone ⟨t, ht, heq, hpos⟩
    have hf : ∀ᶠ z in 𝓝[>] t, η ≤ excess q b r y u z := by
      rcases he.lt_or_eq with hstrict | heq
      · exact ((cf.continuousAt.eventually (lt_mem_nhds hstrict)).mono
          (fun _ hz => hz.le)).filter_mono nhdsWithin_le_nhds
      have hupper := barrier_upper hq hb w hyt
      unfold excess at heq
      have hdiff : 0 < sin (y t) + r - u t := by
        have hsin := sin_nonneg_of_mem_Icc hyt
        by_contra! hbad
        nlinarith [w.hr, mul_nonneg hsin w.hr.le]
      have hd := increase_right (excess_deriv dy du r t) (mul_pos (mul_pos hb hpos) hdiff)
      filter_upwards [hd] with z hz
      exact he.trans hz.le
    have hl := increase_right (dy t) hpos
    have hr := (cy.continuousAt.eventually (gt_mem_nhds hlt)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi t))
    have hv := (cu.continuousAt.eventually (lt_mem_nhds hpos)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi t))
    filter_upwards [hl, hr, hv, hf] with z h₁ h₂ h₃ h₄
    exact ⟨⟨hyt.1.trans h₁.le, h₂.le⟩, h₃.le, h₄⟩
  exact no_ceiling (s := s) (L := π) dy hsqrt
    (fun t ht => hspeed t (hall t ht)) (fun t ht => (hall t ht).1.2)

/-! ## C. Iteration over all periods -/

private lemma next_section (h : Flow q b x v) (w : Interior q b d r)
    (hs : 2 + r ≤ π * (q - r)) (hx : sin (x s) = 0) (hv : v s < 0) :
    ∃ t ≥ s, x t = x s - π ∧ v t < 0 := by
  let y (t : ℝ) := x s - x t
  have dy (t : ℝ) : HasDerivAt y (-v t) t := (h.dx t).const_sub _
  have du (t : ℝ) : HasDerivAt (-v) (sin (y t) * cos (y t) + b * q - b * -v t) t := by
    refine (h.dv t).neg.congr_deriv ?_
    unfold y
    rw [sin_sub, cos_sub, hx]
    have hc := sin_sq_add_cos_sq (x s)
    rw [hx, zero_pow (by decide : 2 ≠ 0), zero_add] at hc
    linear_combination sin (x t) * cos (x t) * hc
  obtain ⟨t, ht, hy, hu⟩ := one_period (u := -v) h.hq h.hb w hs dy du
    (show y s = 0 by unfold y; ring) (neg_pos.mpr hv)
  unfold y at hy
  exact ⟨t, ht, by linarith, neg_pos.mp hu⟩

/-- Above the round-trip loss threshold the unwrapped angle attains
arbitrarily negative values. Each negative-speed section crossing leads
to another one exactly π farther downhill. -/
public lemma Crossing.escapes (h : Crossing q b d x v) (w : Interior q b d r)
    (hd : 4 + margin r < d) : ∀ L : ℝ, ∃ t ≥ 0, x t < L := by
  have hs : 2 + r ≤ π * (q - r) := by
    have he := w.exit
    unfold margin at hd he
    linarith [w.hr, mul_pos pi_pos w.hr]
  have hseq (n : ℕ) : ∃ t ≥ 0, x t = -(n : ℝ) * π ∧ sin (x t) = 0 ∧ v t < 0 := by
    induction n with
    | zero =>
      obtain ⟨t, ht, hx, hv⟩ := h.returns w hd
      exact ⟨t, ht, by simpa using hx, by rw [hx, sin_zero], hv⟩
    | succ n ih =>
      obtain ⟨s, h₀, hx, hsin, hv⟩ := ih
      obtain ⟨t, ht, hy, hu⟩ := next_section h.toFlow w hs hsin hv
      refine ⟨t, h₀.trans ht, ?_, ?_, hu⟩
      · rw [hy, hx, Nat.cast_succ]
        ring
      · rw [hy, sin_sub_pi, hsin, neg_zero]
  intro L
  obtain ⟨n, hn⟩ := exists_nat_gt (-L / π)
  obtain ⟨t, ht, hx, _, _⟩ := hseq n
  exact ⟨t, ht, by linarith [(div_lt_iff₀ pi_pos).mp hn]⟩

end EarthScience.SpinOrbit
