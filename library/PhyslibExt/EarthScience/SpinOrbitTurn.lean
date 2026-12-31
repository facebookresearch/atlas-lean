/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module


public import PhyslibExt.EarthScience.SpinOrbitPassage
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turning and capture in one spin–orbit well

Energy loss during the first excursion separates trapping from return to the entry angle.

## i. Overview

Measure the initial energy in units of the dimensionless drag b. The
sampling interval has width πq + 2 in these units. With a small margin
removed at each endpoint, the trajectory turns in the right half of the
well. The loss over a round trip then separates a trapping region from
a region of negative-speed return to the incoming section.

## ii. Key results

* `EarthScience.SpinOrbit.Crossing.turn` gives a first turning point.
* `EarthScience.SpinOrbit.Crossing.trapped` confines the trajectory to a single well.
* `EarthScience.SpinOrbit.Crossing.returns` gives a negative-speed return.

## iii. Table of contents

* A. Motion in a bounded strip
* B. Separation from the incoming and outgoing thresholds
* C. The first turn
* D. Trapping or return

## iv. References

* ATLAS, *Goldreich–Peale spin–orbit resonance capture probability theorem*,
  weak-torque limit for the averaged equation.
-/

namespace EarthScience.SpinOrbit

open Real Set Filter
open scoped Topology

variable {q b d r s t : ℝ} {x v : ℝ → ℝ}

/-! ## A. Motion in a bounded strip -/

/-- A positive uniform lower bound on the derivative excludes an upper
bound on the function for all future time. -/
public lemma no_ceiling {f g : ℝ → ℝ} {m L : ℝ} (hd : ∀ u, HasDerivAt f (g u) u)
    (hm : 0 < m) (hg : ∀ u ≥ s, m ≤ g u) (hf : ∀ u ≥ s, f u ≤ L) : False := by
  let T := s + (L - f s + 1) / m
  have hs : s ≤ T := le_add_of_nonneg_right (div_nonneg (by linarith [hf s le_rfl]) hm.le)
  have hT : m * (T - s) = L - f s + 1 := by
    unfold T
    rw [add_sub_cancel_left]
    field_simp
  have h := nondecreasing_between hs
    (fun u => (hd u).fun_sub ((hasDerivAt_id' u).const_mul m))
    (fun u hu => by linarith [hg u hu.1])
  linarith [hf T hs]

/-- A strictly positive derivative at a boundary sends the trajectory
strictly above its boundary value for nearby later times. -/
public lemma increase_right {f : ℝ → ℝ} {y : ℝ} (hd : HasDerivAt f y t) (hy : 0 < y) :
    ∀ᶠ u in 𝓝[>] t, f t < f u := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [h.eventually (lt_mem_nhds hy), self_mem_nhdsWithin] with u hu htu
  exact (slope_pos_iff_of_le (show t < u from htu).le).mp hu

/-- Continuous induction up to any finite time. A closed condition
continues if every prefix on which it holds can be extended to the right. -/
public lemma propagate {P : ℝ → Prop} (hc : IsClosed {t | P t}) (hs : P s)
    (he : ∀ u ≥ s, (∀ t ∈ Icc s u, P t) → ∀ᶠ t in 𝓝[>] u, P t) :
    ∀ t ≥ s, P t := by
  intro t ht
  have hc' := hc.inter (isClosed_Icc (a := s) (b := t))
  have h := hc'.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hs
    (fun u hu hsub => he u hu.1 (fun _ hu' => hsub hu'))
  exact h (right_mem_Icc.mpr ht)

-- Above π/2, the derivative of v + bx is at most -bq. A bounded
-- trajectory therefore cannot stay there indefinitely.
private lemma leave_right (h : Flow q b x v) (hx : ∀ t ≥ s, x t ∈ Icc (π / 2) π)
    (he : 2 * level q b x v s ≤ 1) : False := by
  have hd (u : ℝ) := ((h.dv u).fun_add ((h.dx u).const_mul b)).neg
  apply no_ceiling (s := s) (L := 2) hd (mul_pos h.hb h.hq)
  · intro u hu
    have h₁ := sin_nonneg_of_nonneg_of_le_pi (by linarith [(hx u hu).1, pi_pos]) (hx u hu).2
    have h₂ := cos_nonpos_of_pi_div_two_le_of_le (hx u hu).1 (by linarith [(hx u hu).2, pi_pos])
    linarith [mul_nonpos_of_nonneg_of_nonpos h₁ h₂]
  · intro u hu
    have hp : 0 ≤ x u := by linarith [(hx u hu).1, pi_pos]
    have hb := mul_nonneg h.hb.le hp
    have hE : 2 * level q b x v u ≤ 1 := by linarith [h.decrease hu]
    unfold level at hE
    have hv : -2 ≤ v u := by
      nlinarith [mul_nonneg (mul_nonneg h.hb.le h.hq.le) hp, sin_sq_add_cos_sq (x u),
        sq_nonneg (cos (x u))]
    change -(v u + b * x u) ≤ 2
    linarith

-- In the left half of the well a uniform lower bound on speed rules out
-- indefinite residence on a monotone arc.
private lemma no_stall (h : Flow q b x v) (hx : ∀ t ≥ s, x t ∈ Icc 0 π)
    (he : 2 * level q b x v s ≤ 1) {m : ℝ} (hm : 0 < m)
    (hs : ∀ t ≥ s, x t ≤ π / 2 → m ≤ v t ^ 2)
    (hv : (∀ t ≥ s, 0 ≤ v t) ∨ (∀ t ≥ s, v t ≤ 0)) : False := by
  rcases hv with hp | hn
  · apply no_ceiling (s := s) (L := π) h.dx (sqrt_pos.mpr hm) _ (fun t ht => (hx t ht).2)
    intro t ht
    have hl : x t ≤ π / 2 := by
      by_contra! hr
      apply leave_right (s := t) h _ (by linarith [h.decrease ht])
      intro u hu
      exact ⟨hr.le.trans (nondecreasing_between hu h.dx fun z hz => hp z (ht.trans hz.1)),
        (hx u (ht.trans hu)).2⟩
    exact (sqrt_le_iff.mpr ⟨hp t ht, hs t ht hl⟩)
  · have hleft : ∃ u ≥ s, x u ≤ π / 2 := by
      by_contra! hright
      exact leave_right h (fun u hu => ⟨(hright u hu).le, (hx u hu).2⟩) he
    obtain ⟨u, hu, hleft⟩ := hleft
    apply no_ceiling (s := u) (L := 0) (fun t => (h.dx t).neg) (sqrt_pos.mpr hm)
    · intro t ht
      have hl := (nonincreasing_between ht h.dx fun z hz => hn z (hu.trans hz.1)).trans hleft
      exact sqrt_le_iff.mpr ⟨neg_nonneg.mpr (hn t (hu.trans ht)), by
        rw [neg_sq]
        exact hs t (hu.trans ht) hl⟩
    · intro t ht
      exact neg_nonpos.mpr (hx t (hu.trans ht)).1

/-! ## B. Separation from the incoming and outgoing thresholds -/

/-- The excess energy d is expressed in units of the drag b. -/
public structure Crossing (q b d : ℝ) (x v : ℝ → ℝ) : Prop extends Flow q b x v where
  /-- The incoming angle is zero after shifting by π/2. -/
  start : x 0 = 0
  /-- Initial motion is in the positive direction. -/
  positive : 0 < v 0
  /-- The normalized initial energy is bd. -/
  initial : level q b x v 0 = b * d

/-- Width removed around each transition when the allowed speed error is r. -/
@[expose] public noncomputable def margin (r : ℝ) : ℝ := (3 + 2 * π) * r

/-- Small-drag and interior-offset conditions for one passage. -/
public structure Interior (q b d r : ℝ) : Prop where
  /-- Positive speed tolerance. -/
  hr : 0 < r
  /-- The tolerance is at most one. -/
  hr₁ : r ≤ 1
  /-- The initial velocity perturbation is small. -/
  weak : 2 * b * (π * q + 2) ≤ r ^ 2
  /-- The potential shift at the incoming section is small. -/
  tilt : b * (q + 2) ^ 2 * π ^ 2 ≤ 8 * r
  /-- The entry energy clears the shifted saddle. -/
  enter : margin r < d
  /-- The entry energy stays away from the next full-turn threshold. -/
  exit : d < π * q + 2 - margin r

private lemma energy_cap (h : Crossing q b d x v) (w : Interior q b d r) (ht : 0 ≤ t) :
    2 * level q b x v t ≤ r ^ 2 := by
  have hr := w.hr
  have hm : 0 < margin r := by unfold margin; positivity
  have hd : d ≤ π * q + 2 := by linarith [w.exit]
  linarith only [h.decrease ht, h.initial, w.weak, mul_le_mul_of_nonneg_left hd h.hb.le]

private lemma action_pos (hr : 0 ≤ r) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ upperAction r y := by
  exact add_nonneg (sub_nonneg.mpr (cos_le_one _)) (mul_nonneg hr hy)

private lemma action_le (hr : 0 ≤ r) {y : ℝ} (hy : y ≤ π) : upperAction r y ≤ 2 + r * π := by
  unfold upperAction
  linarith [neg_one_le_cos y, mul_le_mul_of_nonneg_left hy hr]

-- Completing the square absorbs the small displacement of the first saddle.
private lemma speed_left (h : Flow q b x v) (w : Interior q b d r)
    (hx : x t ∈ Icc 0 (π / 2)) {m : ℝ}
    (he : b * m ≤ level q b x v t + b * upperAction r (x t)) :
    2 * b * (m - r) ≤ v t ^ 2 := by
  have hc := abs_cos_sub_cos_le 0 (x t)
  rw [cos_zero, zero_sub, abs_neg, abs_of_nonneg hx.1] at hc
  have hg : upperAction r (x t) ≤ 2 * x t := by
    unfold upperAction
    linarith [le_of_abs_le hc, mul_le_mul_of_nonneg_right w.hr₁ hx.1]
  have hs : x t ≤ π / 2 * sin (x t) := by
    calc
      _ = π / 2 * (2 / π * x t) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_sin hx.1 hx.2) (by positivity)
  have hq := h.hq
  have hp := h.hb
  have hu := mul_le_mul_of_nonneg_left hs (show 0 ≤ b * (q + 2) by positivity)
  have h₁ := mul_le_mul_of_nonneg_left w.tilt hp.le
  have h₂ := sq_nonneg (sin (x t) - b * (q + 2) * π / 2)
  unfold level at he
  linarith only [he, hu, h₁, h₂, mul_le_mul_of_nonneg_left hg hp.le]

-- The lower action makes it impossible to reach the next section at π.
private lemma below_pi (h : Crossing q b d x v) (w : Interior q b d r) :
    ∀ t ≥ 0, x t < π := by
  have hr := w.hr
  have hp := h.hb
  have hb : 2 * b * q * π ≤ r ^ 2 := by linarith [w.weak]
  have strict (u : ℝ) (hu : 0 ≤ u) (hx : ∀ t ∈ Icc 0 u, x t ≤ π) : x u < π := by
    refine (hx u (right_mem_Icc.mpr hu)).lt_of_ne ?_
    intro heq
    have hlevel : b * q * π ≤ level q b x v u := by
      unfold level
      rw [heq, sin_pi]
      linarith [sq_nonneg (v u)]
    have hpos := (mul_pos (mul_pos hp h.hq) pi_pos).le.trans hlevel
    have hl := h.loss_lower hr.le hb hu hx hpos 1 (by simp)
    rw [heq, h.start, lowerAction_zero, h.initial] at hl
    have ha := lowerAction_bound r pi_pos.le
    rw [cos_pi] at ha
    have hd := mul_lt_mul_of_pos_left w.exit hp
    unfold margin at hd
    linarith only [hlevel, hl, mul_le_mul_of_nonneg_left ha hp.le, hd, mul_pos hp hr,
      mul_pos (mul_pos hp hr) pi_pos]
  have hle : ∀ t ≥ 0, x t ≤ π := by
    apply propagate (P := fun t => x t ≤ π) (isClosed_le h.angle continuous_const)
      (by rw [h.start]; exact pi_pos.le)
    intro u hu hx
    exact ((h.angle.continuousAt.eventually (gt_mem_nhds (strict u hu hx))).mono
      (fun _ hz => hz.le)).filter_mono nhdsWithin_le_nhds
  exact fun t ht => strict t ht (fun u hu => hle u hu.1)

/-! ## C. The first turn -/

private lemma outgoing_estimate (h : Crossing q b d x v) (w : Interior q b d r)
    (ht : 0 ≤ t) (hv : ∀ u ∈ Icc 0 t, 0 ≤ v u) :
    x t ∈ Icc 0 π ∧ b * d ≤ level q b x v t + b * upperAction r (x t) := by
  have hx (u : ℝ) (hu : u ∈ Icc 0 t) : x u ∈ Icc 0 π := by
    have hm := nondecreasing_between hu.1 h.dx
      (fun z hz => hv z ⟨hz.1, hz.2.trans hu.2⟩)
    rw [h.start] at hm
    exact ⟨hm, (below_pi h w u hu.1).le⟩
  refine ⟨hx t (right_mem_Icc.mpr ht), ?_⟩
  have hl := h.loss_upper w.hr.le ht (energy_cap h w le_rfl) hx 1 (by simp)
    (fun u hu => by simpa using hv u hu)
  simpa [h.start, h.initial, upperAction] using hl

private lemma first_turn (h : Crossing q b d x v) (w : Interior q b d r) :
    ∃ s ≥ 0, v s = 0 ∧ ∀ u ∈ Icc 0 s, 0 ≤ v u := by
  have hzero : ∃ t ≥ 0, v t = 0 := by
    by_contra! hne
    have hv (u : ℝ) (hu : 0 ≤ u) : 0 ≤ v u := by
      by_contra! hneg
      obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' hu h.speed.continuousOn
        (show (0 : ℝ) ∈ Icc (v u) (v 0) from ⟨hneg.le, h.positive.le⟩)
      exact hne t ht.1 hz
    have he (u : ℝ) (hu : 0 ≤ u) :=
      outgoing_estimate h w hu (fun t ht => hv t ht.1)
    have hr := w.hr
    have hd : r < d := by
      have hm := w.enter
      unfold margin at hm
      linarith [mul_pos pi_pos hr]
    apply no_stall h.toFlow (fun u hu => (he u hu).1)
      ((energy_cap h w le_rfl).trans (by nlinarith [w.hr₁]))
      (mul_pos (mul_pos two_pos h.hb) (sub_pos.mpr hd)) _ (Or.inl hv)
    exact fun t ht hl => speed_left h.toFlow w ⟨(he t ht).1.1, hl⟩ (he t ht).2
  obtain ⟨t, ht, hz⟩ := hzero
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := t)).inter_right
    (isClosed_eq h.speed (continuous_const (y := (0 : ℝ))))
  obtain ⟨s, hs, hmin⟩ := hc.exists_isMinOn ⟨t, right_mem_Icc.mpr ht, hz⟩
    (continuous_id (X := ℝ)).continuousOn
  refine ⟨s, hs.1.1, hs.2, ?_⟩
  intro u hu
  by_contra! hneg
  obtain ⟨z, hzu, hz⟩ := intermediate_value_Icc' hu.1 h.speed.continuousOn
    (show (0 : ℝ) ∈ Icc (v u) (v 0) from ⟨hneg.le, h.positive.le⟩)
  have hsz : s ≤ z := hmin ⟨⟨hzu.1, hzu.2.trans (hu.2.trans hs.1.2)⟩, hz⟩
  have heq := le_antisymm hu.2 (hsz.trans hzu.2)
  rw [heq, show v s = 0 from hs.2] at hneg
  exact lt_irrefl _ hneg

/-- For an incoming crossing satisfying `Interior q b d r`, there is a time
$s\ge 0$ with $v(s)=0$ and $\pi/2<x(s)<\pi$. The velocity is nonnegative on $[0,s]$
and the energy loss up to $s$ is at most $b$ times `upperAction r (x s)`. -/
public lemma Crossing.turn (h : Crossing q b d x v) (w : Interior q b d r) :
    ∃ s ≥ 0, v s = 0 ∧ x s ∈ Ioo (π / 2) π ∧ (∀ u ∈ Icc 0 s, 0 ≤ v u) ∧
      b * d ≤ level q b x v s + b * upperAction r (x s) := by
  obtain ⟨s, hs, hz, hv⟩ := first_turn h w
  obtain ⟨hx, he⟩ := outgoing_estimate h w hs hv
  refine ⟨s, hs, hz, ⟨?_, below_pi h w s hs⟩, hv, he⟩
  by_contra! hl
  have hspeed := speed_left h.toFlow w ⟨hx.1, hl⟩ he
  rw [hz, zero_pow (by decide : 2 ≠ 0)] at hspeed
  have hd : r < d := by
    have hm := w.enter
    unfold margin at hm
    linarith [w.hr, mul_pos pi_pos w.hr]
  exact (not_lt.mpr hspeed) (mul_pos (mul_pos two_pos h.hb) (sub_pos.mpr hd))

/-! ## D. Trapping or return -/

/-- For an incoming crossing satisfying `Interior q b d r` and
`d < 4 - margin r`, the angle remains in $[0,\pi]$ for all future times. -/
public lemma Crossing.trapped (h : Crossing q b d x v) (w : Interior q b d r)
    (hd : d < 4 - margin r) : ∀ t ≥ 0, x t ∈ Icc 0 π := by
  obtain ⟨s, hs, hz, hx, hv, _⟩ := h.turn w
  intro t ht
  refine ⟨?_, (below_pi h w t ht).le⟩
  rcases le_total t s with hts | hst
  · have hm := nondecreasing_between ht h.dx
      (fun u hu => hv u ⟨hu.1, hu.2.trans hts⟩)
    rwa [h.start] at hm
  by_contra! hneg
  obtain ⟨u, hu, hu₀⟩ := intermediate_value_Icc' hst h.angle.continuousOn
    (show (0 : ℝ) ∈ Icc (x t) (x s) from ⟨hneg.le, by linarith [hx.1, pi_pos]⟩)
  have huE : 0 ≤ level q b x v u := by
    unfold level
    rw [hu₀, sin_zero]
    linarith [sq_nonneg (v u)]
  have hsE := huE.trans (h.decrease hu.1)
  have hp := h.hb
  have hb : 2 * b * q * π ≤ r ^ 2 := by linarith [w.weak]
  have hout := h.loss_lower w.hr.le hb hs
    (fun z hZ => (below_pi h w z hZ.1).le) hsE 1 (by simp)
  have hback := h.loss_lower w.hr.le hb hu.1
    (fun z hZ => (below_pi h w z (hs.trans hZ.1)).le) huE (-1) (by simp)
  rw [h.initial, h.start, lowerAction_zero] at hout
  rw [hu₀, lowerAction_zero] at hback
  have hsin : sin (x s) ^ 2 ≤ r ^ 2 := by
    unfold level at hsE
    rw [hz] at hsE
    linarith [mul_le_mul_of_nonneg_left hx.2.le (mul_nonneg hp.le h.hq.le)]
  have hc := cos_nonpos_of_pi_div_two_le_of_le hx.1.le (by linarith [hx.2, pi_pos])
  have hcos : 1 + cos (x s) ≤ r ^ 2 := by
    nlinarith [sin_sq_add_cos_sq (x s), neg_one_le_cos (x s)]
  have ha : 4 - margin r ≤ 2 * lowerAction r (x s) := by
    have hr := w.hr
    unfold margin
    nlinarith [lowerAction_bound r (show 0 ≤ x s by linarith [hx.1, pi_pos]),
      mul_le_mul_of_nonneg_left hx.2.le hr.le, w.hr₁]
  linarith only [hout, hback, huE, mul_le_mul_of_nonneg_left ha hp.le,
    mul_lt_mul_of_pos_left hd hp]

private lemma return_speed (h : Crossing q b d x v) (w : Interior q b d r)
    (hd : 4 + margin r < d) (hs : 0 ≤ s)
    (ho : b * d ≤ level q b x v s + b * upperAction r (x s))
    (ht : s ≤ t) (harc : ∀ u ∈ Icc s t, 0 ≤ x u ∧ v u ≤ 0) (hl : x t ≤ π / 2) :
    2 * b * r ≤ v t ^ 2 := by
  have hr := w.hr
  have hp := h.hb
  have hxt := (harc t (right_mem_Icc.mpr ht)).1
  have hin := h.loss_upper hr.le ht (energy_cap h w hs)
    (fun u hu => ⟨(harc u hu).1, (below_pi h w u (hs.trans hu.1)).le⟩)
    (-1) (by norm_num) (fun u hu => by linarith [(harc u hu).2])
  have hg := mul_le_mul_of_nonneg_left (action_le hr.le (below_pi h w s hs).le) hp.le
  have hpos := mul_nonneg hp.le (action_pos hr.le hxt)
  have hE : b * (2 * r) ≤ level q b x v t + b * upperAction r (x t) := by
    unfold margin at hd
    linarith only [ho, hin, hg, hpos, mul_lt_mul_of_pos_left hd hp, mul_pos hp hr]
  linarith only [speed_left h.toFlow w ⟨hxt, hl⟩ hE]

/-- For an incoming crossing satisfying `Interior q b d r` and
`4 + margin r < d`, the angle returns to zero with strictly negative velocity. -/
public lemma Crossing.returns (h : Crossing q b d x v) (w : Interior q b d r)
    (hd : 4 + margin r < d) : ∃ t ≥ 0, x t = 0 ∧ v t < 0 := by
  obtain ⟨s, hs, hz, hx, _, ho⟩ := h.turn w
  by_contra hnone
  have hm := mul_pos (mul_pos two_pos h.hb) w.hr
  have harc : ∀ t ≥ s, 0 ≤ x t ∧ v t ≤ 0 := by
    apply propagate (P := fun u => 0 ≤ x u ∧ v u ≤ 0)
      ((isClosed_le continuous_const h.angle).inter (isClosed_le h.speed continuous_const))
      ⟨by linarith [hx.1, pi_pos], hz.le⟩
    intro u hu huarc
    obtain ⟨hux, huv⟩ := huarc u (right_mem_Icc.mpr hu)
    have hspeed := return_speed h w hd hs ho hu huarc
    have hneg (hl : x u ≤ π / 2) : v u < 0 :=
      huv.lt_of_ne (fun he => by have := hspeed hl; rw [he] at this; nlinarith)
    have hpos : 0 < x u := by
      refine hux.lt_of_ne ?_
      intro he
      exact hnone ⟨u, hs.trans hu, he.symm, hneg (by linarith [pi_pos])⟩
    have hv : ∀ᶠ t in 𝓝[>] u, v t < 0 := by
      rcases huv.lt_or_eq with hn | he
      · exact (h.speed.continuousAt.eventually (gt_mem_nhds hn)).filter_mono nhdsWithin_le_nhds
      have hleft : π / 2 < x u := lt_of_not_ge (fun hl => (hneg hl).ne he)
      have hright := below_pi h w u (hs.trans hu)
      have hsin := sin_nonneg_of_nonneg_of_le_pi hux hright.le
      have hcos := cos_nonpos_of_pi_div_two_le_of_le hleft.le (by linarith [pi_pos])
      have hv' := increase_right (h.dv u).neg (by
        rw [he]
        linarith [mul_nonpos_of_nonneg_of_nonpos hsin hcos, mul_pos h.hb h.hq])
      filter_upwards [hv'] with z hz'
      exact (neg_lt_neg_iff.mp hz').trans_eq he
    have hpos' := (h.angle.continuousAt.eventually (lt_mem_nhds hpos)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi u))
    filter_upwards [hpos', hv] with z hz₁ hz₂
    exact ⟨hz₁.le, hz₂.le⟩
  apply no_stall h.toFlow
    (fun t ht => ⟨(harc t ht).1, (below_pi h w t (hs.trans ht)).le⟩)
    ((energy_cap h w hs).trans (by nlinarith [w.hr, w.hr₁])) hm _
    (Or.inr fun t ht => (harc t ht).2)
  exact fun t ht => return_speed h w hd hs ho ht (fun u hu => harc u hu.1)

end EarthScience.SpinOrbit
