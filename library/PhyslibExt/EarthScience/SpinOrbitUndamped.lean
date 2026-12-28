/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module


public import PhyslibExt.EarthScience.SpinOrbitDynamics
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Capture under constant spin–orbit torque without drag

With positive opposing torque and no drag, at most countably many entry energies lead to capture.

## i. Overview

The energy includes a linear potential from the constant opposing torque.
A trajectory entering at the unperturbed separatrix with positive excess
energy cannot stay bounded in both time directions. A forward-bounded
trajectory therefore never turns, by time reversal. Its limiting state is
an equilibrium, so the possible initial energies form a countable set.

## ii. Key results

* `EarthScience.SpinOrbit.capture_countable` counts the exceptional positive offsets.
* `EarthScience.SpinOrbit.capture_volume_zero` gives zero measure on the crossing interval.

## iii. Table of contents

* A. Incoming trajectories and time reversal
* B. Approach to equilibrium
* C. Exceptional energies

## iv. References

* ATLAS, *Goldreich–Peale spin–orbit resonance capture probability theorem*,
  averaged equation and the zero-drag case.
-/

namespace EarthScience.SpinOrbit

open Real Filter Set MeasureTheory
open scoped Topology

/-! ## A. Incoming trajectories and time reversal -/

-- Minimize a quadratic perturbation on a sufficiently long finite interval.
-- At its minimum the original speed is small and the angle has not increased.
private lemma exists_slow_point {γ w : ℝ → ℝ} (hd : ∀ t, HasDerivAt γ (w t) t)
    {L δ : ℝ} (hL : ∀ t, L ≤ γ t) (hδ : 0 < δ) :
    ∃ t, γ t ≤ γ 0 ∧ w t ^ 2 < 2 * δ := by
  let D := γ 0 - L + 1
  have hD : 0 < D := by unfold D; linarith [hL 0]
  let κ := δ / (4 * D)
  have hκ : 0 < κ := by unfold κ; positivity
  have hkD : 4 * κ * D = δ := by unfold κ; field_simp
  let T := √(D / κ)
  have hT : 0 < T := sqrt_pos.mpr (by positivity)
  have hT2 : κ * T ^ 2 = D := by
    unfold T
    rw [sq_sqrt (by positivity)]
    field_simp
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have h₀ : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hF : Continuous (fun t => γ t + κ * t ^ 2) := by fun_prop
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMinOn ⟨0, h₀⟩ hF.continuousOn
  have hval : γ u + κ * u ^ 2 ≤ γ 0 := by simpa using hm h₀
  have hsize : κ * u ^ 2 < D := by unfold D; linarith [hL u]
  have hl : -T < u := hu.1.lt_of_ne fun he => by rw [← he, neg_sq] at hsize; linarith
  have hr : u < T := hu.2.lt_of_ne fun he => by rw [he] at hsize; linarith
  have hz := (hm.isLocalMin (Icc_mem_nhds hl hr)).hasDerivAt_eq_zero
    ((hd u).fun_add (((hasDerivAt_id' u).pow 2).const_mul κ))
  norm_num at hz
  have hw : w u = -2 * κ * u := by linarith
  refine ⟨u, by linarith [mul_nonneg hκ.le (sq_nonneg u)], ?_⟩
  calc
    w u ^ 2 = 4 * κ * (κ * u ^ 2) := by rw [hw]; ring
    _ < 4 * κ * D := mul_lt_mul_of_pos_left hsize (by positivity)
    _ < 2 * δ := by linarith

variable {ω a δ : ℝ} {γ w : ℝ → ℝ}

/-- With no drag and $a\ge 0$, a solution starting at $-\pi/2$ with velocity
$\sqrt{2\delta}$ for $\delta>0$ has no lower bound on its angle over all real times. -/
public lemma no_global_lower_bound (h : Solves ω a 0 γ w) (ha : 0 ≤ a)
    (hδ : 0 < δ) (hγ : γ 0 = -(π / 2)) (hw : w 0 = √(2 * δ)) :
    ¬ ∃ L, ∀ t, L ≤ γ t := by
  rintro ⟨L, hL⟩
  obtain ⟨u, hu, hslow⟩ := exists_slow_point h.1 hL hδ
  have he := energy_conserved h u 0
  unfold energy at he
  rw [hγ, hw, show 2 * -(π / 2) = -π by ring, cos_neg, cos_pi, sq_sqrt (by positivity)] at he
  rw [hγ] at hu
  have hcos : 0 ≤ cos (2 * γ u) + 1 := by linarith [neg_one_le_cos (2 * γ u)]
  nlinarith only [he, hslow, mul_nonneg (sq_nonneg ω) hcos, mul_le_mul_of_nonneg_left hu ha]

/-- Without drag, a zero of the angular velocity is a time-reflection axis. -/
public lemma reflect_at_rest (h : Solves ω a 0 γ w) {s : ℝ} (hs : w s = 0) (t : ℝ) :
    γ t = γ (2 * s - t) := by
  have hd (x : ℝ) : HasDerivAt (fun u => 2 * s - u) (-1) x := (hasDerivAt_id' x).const_sub _
  have hr : Solves ω a 0 (fun u => γ (2 * s - u)) (fun u => -w (2 * s - u)) := by
    constructor
    · intro u
      simpa [Function.comp_def] using (h.1 (2 * s - u)).comp u (hd u)
    · intro u
      simpa only [Function.comp_def, Pi.neg_def, mul_neg_one, neg_neg, zero_mul, sub_zero]
        using ((h.2 (2 * s - u)).comp u (hd u)).neg
  have he : 2 * s - s = s := by ring
  exact congrFun (h.unique (t₀ := s) hr (by rw [he]) (by rw [he, hs, neg_zero])).1 t

/-- With no drag and $a\ge 0$, suppose the initial angle is $-\pi/2$ and the
initial velocity is $\sqrt{2\delta}$ for $\delta>0$. If the angle is bounded below in
forward time, the velocity is strictly positive at every real time. -/
public lemma incoming_speed_pos (h : Solves ω a 0 γ w) (ha : 0 ≤ a)
    (hδ : 0 < δ) (hγ : γ 0 = -(π / 2)) (hw : w 0 = √(2 * δ))
    {L : ℝ} (hL : ∀ t ≥ 0, L ≤ γ t) (t : ℝ) : 0 < w t := by
  by_contra! ht
  have hcw : Continuous w := continuous_iff_continuousAt.mpr fun s => (h.2 s).continuousAt
  have hpos : 0 < w 0 := by rw [hw]; positivity
  obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hcw (show 0 ∈ Icc (w t) (w 0) from ⟨ht, hpos.le⟩)
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun u => (h.1 u).continuousAt
  have h₀ : (0 : ℝ) ∈ Icc (min (2 * s) 0) 0 := ⟨min_le_right _ _, le_rfl⟩
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMinOn ⟨0, h₀⟩ hc.continuousOn
  apply no_global_lower_bound h ha hδ hγ hw
  refine ⟨min L (γ u), fun x => ?_⟩
  rcases le_total 0 x with hx | hx
  · exact (min_le_left _ _).trans (hL x hx)
  rcases le_total (2 * s) x with hx' | hx'
  · exact (min_le_right _ _).trans (hu ⟨(min_le_left _ _).trans hx', hx⟩)
  rw [reflect_at_rest h hs x]
  exact (min_le_left _ _).trans (hL _ (sub_nonneg.mpr hx'))

/-! ## B. Approach to equilibrium -/

-- The mean value theorem on translates of [0, 1] determines the limit
-- of a convergent derivative whenever the function also converges.
private lemma derivative_limit_zero {f g : ℝ → ℝ} {A B : ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t)
    (hf : Tendsto f atTop (𝓝 A)) (hg : Tendsto g atTop (𝓝 B)) : B = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  choose ξ hξ he using fun t : ℝ =>
    exists_hasDerivAt_eq_slope f g (a := t) (b := t + 1) (by linarith)
      hc.continuousOn (fun u _ => hd u)
  have htop : Tendsto ξ atTop atTop := tendsto_atTop_mono (fun t => (hξ t).1.le) tendsto_id
  have hshift : Tendsto (fun t => t + 1) atTop (atTop : Filter ℝ) :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hzero : Tendsto (g ∘ ξ) atTop (𝓝 0) := by
    have heq : g ∘ ξ = fun t => f (t + 1) - f t := by
      funext t
      simp [he]
    rw [heq]
    simpa [Function.comp_def] using (hf.comp hshift).sub hf
  exact tendsto_nhds_unique (hg.comp htop) hzero

/-- With no drag and $a\ge 0$, suppose the initial angle is $-\pi/2$ and the
initial velocity is $\sqrt{2\delta}$ for $\delta>0$. If the angle is bounded in forward
time, it converges to a stationary point of the tilted potential at the initial energy,
and the velocity tends to zero. -/
public lemma captured_limit (h : Solves ω a 0 γ w) (ha : 0 ≤ a)
    (hδ : 0 < δ) (hγ : γ 0 = -(π / 2)) (hw : w 0 = √(2 * δ))
    {B : ℝ} (hB : ∀ t ≥ 0, |γ t| ≤ B) :
    ∃ x, Tendsto γ atTop (𝓝 x) ∧ Tendsto w atTop (𝓝 0) ∧
      -(ω ^ 2 / 2) * sin (2 * x) - a = 0 ∧
      energy ω a x 0 = energy ω a (γ 0) (w 0) := by
  have hpos := incoming_speed_pos h ha hδ hγ hw (L := -B)
    (fun t ht => (abs_le.mp (hB t ht)).1)
  have hmono : Monotone γ := by
    apply StrictMono.monotone
    exact strictMono_of_deriv_pos fun t => by rw [(h.1 t).deriv]; exact hpos t
  have hbdd : BddAbove (range γ) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (hmono (le_max_left t 0)).trans (abs_le.mp (hB _ (le_max_right t 0))).2
  let x := ⨆ t, γ t
  have hx : Tendsto γ atTop (𝓝 x) := tendsto_atTop_ciSup hmono hbdd
  let E := energy ω a (γ 0) (w 0)
  let v (u : ℝ) := √(2 * (E - energy ω a u 0))
  have hv : Continuous v := by unfold v energy; fun_prop
  have heq : v ∘ γ = w := by
    funext t
    have he : 2 * (E - energy ω a (γ t) 0) = w t ^ 2 := by
      unfold E
      rw [energy_conserved h 0 t]
      unfold energy
      ring
    exact (congrArg Real.sqrt he).trans (sqrt_sq (hpos t).le)
  have hlim : Tendsto w atTop (𝓝 (v x)) := heq ▸ ((hv.tendsto x).comp hx)
  have hvx := derivative_limit_zero h.1 hx hlim
  rw [hvx] at hlim
  refine ⟨x, hx, hlim, ?_, ?_⟩
  · have hc : Continuous (fun u : ℝ => -(ω ^ 2 / 2) * sin (2 * u) - a) := by fun_prop
    exact derivative_limit_zero (g := fun t => -(ω ^ 2 / 2) * sin (2 * γ t) - a)
      (fun t => by simpa only [zero_mul, sub_zero] using h.2 t) hlim ((hc.tendsto x).comp hx)
  · have hc : Continuous (fun p : ℝ × ℝ => energy ω a p.1 p.2) := by unfold energy; fun_prop
    have he := (hc.tendsto (x, 0)).comp (hx.prodMk_nhds hlim)
    apply tendsto_nhds_unique he
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun t => energy_conserved h 0 t)

/-! ## C. Exceptional energies -/

-- Each period has at most two equilibrium angles. If the sinusoidal
-- torque vanishes identically the positive constant torque rules them out.
private lemma countable_equilibria (ω : ℝ) (ha : 0 < a) :
    {x : ℝ | -(ω ^ 2 / 2) * sin (2 * x) - a = 0}.Countable := by
  rcases Set.eq_empty_or_nonempty {x : ℝ | -(ω ^ 2 / 2) * sin (2 * x) - a = 0} with he | ⟨y, hy⟩
  · rw [he]
    exact countable_empty
  change -(ω ^ 2 / 2) * sin (2 * y) - a = 0 at hy
  have hc : -(ω ^ 2 / 2) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hy
    linarith
  apply ((countable_range fun k : ℤ => k * π + y).union
    (countable_range fun k : ℤ => (2 * k + 1) * π / 2 - y)).mono
  intro x hx
  change -(ω ^ 2 / 2) * sin (2 * x) - a = 0 at hx
  have hs : sin (2 * y) = sin (2 * x) :=
    mul_left_cancel₀ hc ((sub_eq_zero.mp hy).trans (sub_eq_zero.mp hx).symm)
  obtain ⟨k, hk | hk⟩ := sin_eq_sin_iff.mp hs
  · exact Or.inl ⟨k, by linarith⟩
  · exact Or.inr ⟨k, by linarith⟩

/-- With positive constant opposing torque and no drag, the set of all
captured positive excess energies is at most countable. -/
public lemma capture_countable (ω : ℝ) (ha : 0 < a) :
    {δ : ℝ | 0 < δ ∧ IsCapturedAt ω a 0 δ}.Countable := by
  apply ((countable_equilibria ω ha).image
    (fun x => energy ω a x 0 - energy ω a (-(π / 2)) 0)).mono
  rintro δ ⟨hδ, hcap⟩
  obtain ⟨γ, w, hγ, hw, h⟩ := exists_solution ω a 0 0 (-(π / 2)) (√(2 * δ))
  obtain ⟨B, hB⟩ := hcap γ w hγ hw h.1 h.2
  obtain ⟨x, _, _, hx, he⟩ := captured_limit h ha.le hδ hγ hw hB
  refine ⟨x, hx, ?_⟩
  change energy ω a x 0 - energy ω a (-(π / 2)) 0 = δ
  rw [he, hγ, hw]
  unfold energy
  rw [sq_sqrt (by positivity)]
  ring

/-- For any real frequency and $a>0$, the captured offsets in $(0,\pi a]$
have Lebesgue measure zero when the drag vanishes. -/
public theorem capture_volume_zero (ω : ℝ) (ha : 0 < a) :
    volume {δ | δ ∈ Ioc 0 (π * a) ∧ IsCapturedAt ω a 0 δ} = 0 := by
  apply Set.Countable.measure_zero
  apply (capture_countable ω ha).mono
  rintro δ ⟨hδ, hcap⟩
  exact ⟨hδ.1, hcap⟩

end EarthScience.SpinOrbit
