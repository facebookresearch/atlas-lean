/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.UnderdampedStepResponse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Step response and overshoot of an underdamped second-order system

At natural angular frequency `ω > 0` and damping ratio `0 < ζ < 1`, the closed-form displacement
`response (ζ * ω) (frequency ω ζ)` and velocity `velocity (ζ * ω) (frequency ω ζ)` are the unique
solution of the unit-step problem on the nonnegative half-line. The displacement tends to one and
is largest at its first positive stationary point `π / b`, where it exceeds one by
`exp (-πζ / √(1 - ζ²))`.

## Main statements

* `ControlTheory.UnderdampedStep.solution_and_overshoot`: existence and uniqueness of the solution,
  its closed forms, its limit, its first positive stationary point, the maximum there and the
  overshoot.

## References

* K. J. Åström and R. M. Murray, *Feedback Systems*, 2nd ed., §7.3, equations (7.22)–(7.25) and
  Table 7.1 (not read; unverified).
-/

public section

namespace ControlTheory.UnderdampedStep

open Filter Set
open scoped Topology

-- `√(1 - ζ²)` is positive for `0 < ζ < 1`.
private theorem sqrt_one_sub_sq_pos {ζ : ℝ} (hζ : 0 < ζ) (hζ₁ : ζ < 1) :
    0 < Real.sqrt (1 - ζ ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith)

-- `exp (-π ζ / r) ≤ r` for `r = √(1 - ζ²)`, from `1 + u² ≤ exp (2π u)` for `u = ζ / r ≥ 0`.
private theorem exp_neg_pi_mul_div_le_sqrt {ζ : ℝ} (hζ : 0 < ζ) (hζ₁ : ζ < 1) :
    Real.exp (-(Real.pi * (ζ / Real.sqrt (1 - ζ ^ 2)))) ≤ Real.sqrt (1 - ζ ^ 2) := by
  set r := Real.sqrt (1 - ζ ^ 2) with hr_def
  have hr : 0 < r := sqrt_one_sub_sq_pos hζ hζ₁
  have hr2 : r ^ 2 = 1 - ζ ^ 2 := Real.sq_sqrt (by nlinarith)
  set u := ζ / r with hu_def
  have hu : 0 ≤ u := div_nonneg hζ.le hr.le
  have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hu)
  have hpi : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  have h1 : 1 + u ^ 2 ≤ Real.exp (2 * Real.pi * u) := by
    have hA : 0 ≤ 2 * Real.pi * u := by positivity
    have hB : u ^ 2 ≤ (2 * Real.pi * u) ^ 2 / 2 := by
      have : (2 * Real.pi * u) ^ 2 / 2 = u ^ 2 * (2 * Real.pi ^ 2) := by ring
      rw [this]
      have h2pi : 1 ≤ 2 * Real.pi ^ 2 := by nlinarith
      nlinarith [sq_nonneg u]
    linarith
  have hru : r ^ 2 * (1 + u ^ 2) = 1 := by
    rw [hu_def, div_pow]; field_simp; nlinarith [hr2]
  have h2 : 1 ≤ (r * Real.exp (Real.pi * u)) ^ 2 := by
    have : Real.exp (2 * Real.pi * u) = Real.exp (Real.pi * u) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    calc 1 = r ^ 2 * (1 + u ^ 2) := hru.symm
      _ ≤ r ^ 2 * Real.exp (2 * Real.pi * u) := by gcongr
      _ = (r * Real.exp (Real.pi * u)) ^ 2 := by rw [this]; ring
  have h3 : 1 ≤ r * Real.exp (Real.pi * u) := by
    have hpos : 0 < r * Real.exp (Real.pi * u) := mul_pos hr (Real.exp_pos _)
    nlinarith
  rw [Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith [mul_comm r (Real.exp (Real.pi * u))]

-- The closed-form displacement is largest on the half-line at `π / b`: it increases on
-- `[0, π / b]`, decreases on `[π / b, 2π / b]`, and later stays below `1 + exp (-π ζ / r)`.
private theorem isMaxOn_response {ω ζ : ℝ} (hω : 0 < ω) (hζ : 0 < ζ) (hζ₁ : ζ < 1) :
    IsMaxOn (response (ζ * ω) (frequency ω ζ)) (Ici 0) (Real.pi / frequency ω ζ) := by
  have hb : 0 < frequency ω ζ := frequency_pos hω hζ hζ₁
  have ha : 0 < ζ * ω := mul_pos hζ hω
  have hr : 0 < Real.sqrt (1 - ζ ^ 2) := sqrt_one_sub_sq_pos hζ hζ₁
  have hder : ∀ t, HasDerivAt (response (ζ * ω) (frequency ω ζ))
      (velocity (ζ * ω) (frequency ω ζ) t) t := hasDerivAt_response _ hb.ne'
  have hcont : Continuous (response (ζ * ω) (frequency ω ζ)) :=
    continuous_iff_continuousAt.2 fun t => (hder t).continuousAt
  have hcoef : 0 < ((ζ * ω) ^ 2 + frequency ω ζ ^ 2) / frequency ω ζ := by positivity
  rw [isMaxOn_iff]
  intro t ht
  rcases le_or_gt t (Real.pi / frequency ω ζ) with h1 | h1
  · have hmono : MonotoneOn (response (ζ * ω) (frequency ω ζ))
        (Icc 0 (Real.pi / frequency ω ζ)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont.continuousOn
      · exact fun s _ => (hder s).hasDerivWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hbs : frequency ω ζ * s ≤ Real.pi := by
          have := (lt_div_iff₀ hb).1 hs.2; linarith [mul_comm s (frequency ω ζ)]
        have hsin : 0 ≤ Real.sin (frequency ω ζ * s) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hb.le hs.1.le) hbs
        unfold velocity
        exact mul_nonneg (mul_nonneg hcoef.le (Real.exp_pos _).le) hsin
    exact hmono ⟨ht, h1⟩ ⟨div_nonneg Real.pi_pos.le hb.le, le_rfl⟩ h1
  rcases le_or_gt t (2 * Real.pi / frequency ω ζ) with h2 | h2
  · have hanti : AntitoneOn (response (ζ * ω) (frequency ω ζ))
        (Icc (Real.pi / frequency ω ζ) (2 * Real.pi / frequency ω ζ)) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hcont.continuousOn
      · exact fun s _ => (hder s).hasDerivWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have h1s : Real.pi ≤ frequency ω ζ * s := by
          have := (div_lt_iff₀ hb).1 hs.1; linarith [mul_comm s (frequency ω ζ)]
        have h2s : frequency ω ζ * s ≤ 2 * Real.pi := by
          have := (lt_div_iff₀ hb).1 hs.2; linarith [mul_comm s (frequency ω ζ)]
        have hsin : Real.sin (frequency ω ζ * s) ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := frequency ω ζ * s - Real.pi)
            (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at this
          linarith
        unfold velocity
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hcoef.le (Real.exp_pos _).le) hsin
    have hpi2 : Real.pi / frequency ω ζ ≤ 2 * Real.pi / frequency ω ζ :=
      div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hb.le
    exact hanti ⟨le_rfl, hpi2⟩ ⟨h1.le, h2⟩ h1.le
  · rw [response_eq_phase hω hζ hζ₁, response_at_pi_div _ hb.ne']
    have hratio : ζ * ω * (Real.pi / frequency ω ζ) =
        Real.pi * (ζ / Real.sqrt (1 - ζ ^ 2)) := by
      unfold frequency; field_simp
    have hP := exp_neg_pi_mul_div_le_sqrt hζ hζ₁
    rw [← hratio] at hP
    set P := Real.exp (-(ζ * ω) * (Real.pi / frequency ω ζ)) with hP_def
    have hP' : Real.exp (-(ζ * ω * (Real.pi / frequency ω ζ))) = P := by rw [hP_def, neg_mul]
    rw [hP'] at hP
    have hPpos : 0 < P := Real.exp_pos _
    have hE : Real.exp (-(ζ * ω) * t) ≤ P ^ 2 := by
      rw [hP_def, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have : 2 * Real.pi / frequency ω ζ < t := h2
      have h' : 2 * Real.pi < frequency ω ζ * t := by
        have := (div_lt_iff₀ hb).1 this; linarith [mul_comm t (frequency ω ζ)]
      have hfe : ζ * ω * (2 * Real.pi / frequency ω ζ) ≤ ζ * ω * t := by
        exact mul_le_mul_of_nonneg_left h2.le ha.le
      have : ((2 : ℕ) : ℝ) * (-(ζ * ω) * (Real.pi / frequency ω ζ)) =
          -(ζ * ω * (2 * Real.pi / frequency ω ζ)) := by push_cast; ring
      rw [this]; linarith
    have hsin := Real.neg_one_le_sin (frequency ω ζ * t + Real.arccos ζ)
    have hEr : Real.exp (-(ζ * ω) * t) / Real.sqrt (1 - ζ ^ 2) ≤ P := by
      rw [div_le_iff₀ hr]
      nlinarith [hP, hPpos.le]
    have hEr0 : 0 ≤ Real.exp (-(ζ * ω) * t) / Real.sqrt (1 - ζ ^ 2) := by positivity
    nlinarith

-- Two solutions of the half-line problem agree on the half-line: the energy
-- `(u - v)² + ω² (y - x)²` of their difference does not increase and starts at zero.
private theorem eqOn_of_isSolution {ω ζ : ℝ} (hω : 0 < ω) (hζ : 0 < ζ) {x v y u : ℝ → ℝ}
    (hx : IsSolution ω ζ x v) (hy : IsSolution ω ζ y u) :
    EqOn y x (Ici 0) ∧ EqOn u v (Ici 0) := by
  obtain ⟨hx0, hv0, hxd⟩ := hx
  obtain ⟨hy0, hu0, hyd⟩ := hy
  have hp : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s => y s - x s) (u t - v t) (Ici 0) t :=
    fun t ht => (hyd t ht).1.sub (hxd t ht).1
  have hq : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => u s - v s)
      (-(2 * ζ * ω) * (u t - v t) - ω ^ 2 * (y t - x t)) (Ici 0) t := by
    intro t ht
    convert (hyd t ht).2.sub (hxd t ht).2 using 1
    ring
  have hE : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt
      (fun s => (u s - v s) ^ 2 + ω ^ 2 * (y s - x s) ^ 2)
      (-(4 * ζ * ω) * (u t - v t) ^ 2) (Ici 0) t := by
    intro t ht
    convert ((hq t ht).pow 2).add (((hp t ht).pow 2).const_mul (ω ^ 2)) using 1
    push_cast
    ring
  have hanti : AntitoneOn (fun s => (u s - v s) ^ 2 + ω ^ 2 * (y s - x s) ^ 2) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    · exact fun t ht => (hE t ht).continuousWithinAt
    · intro t ht
      exact (hE t (interior_subset ht)).mono interior_subset
    · intro t _
      have : 0 ≤ ζ * ω := (mul_pos hζ hω).le
      nlinarith [sq_nonneg (u t - v t)]
  have hzero : ∀ t ∈ Ici (0 : ℝ), (u t - v t) ^ 2 + ω ^ 2 * (y t - x t) ^ 2 = 0 := by
    intro t ht
    have h := hanti (Set.mem_Ici.2 le_rfl) ht ht
    simp only [hx0, hy0, hv0, hu0, sub_self] at h
    refine le_antisymm (by simpa using h) (by positivity)
  have hω2 : 0 < ω ^ 2 := by positivity
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have h := hzero t ht
    have : (y t - x t) ^ 2 = 0 := by
      nlinarith [sq_nonneg (u t - v t), sq_nonneg (y t - x t),
        mul_nonneg hω2.le (sq_nonneg (y t - x t))]
    exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
  · have h := hzero t ht
    have : (u t - v t) ^ 2 = 0 := by
      nlinarith [sq_nonneg (u t - v t), mul_nonneg hω2.le (sq_nonneg (y t - x t))]
    exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)

/-- **Step response and overshoot of an underdamped second-order system.** At natural
angular frequency `ω > 0` and damping ratio `0 < ζ < 1`, the unit-step equation
`x'' + 2ζω x' + ω²x = ω²` with `x(0) = x'(0) = 0` has a unique displacement and
velocity on the nonnegative half-line (including right derivatives at zero).
For `r = √(1 - ζ²)` and `b = ω r`, the displacement is
`1 - exp (-ζω t) * (cos (b t) + (ζ / r) * sin (b t))`, equivalently
`1 - (exp (-ζω t) / r) * sin (b t + arccos ζ)`. Its velocity is
`(ω / r) * exp (-ζω t) * sin (b t)`. The displacement tends to one. It attains its
maximum on the half-line at its first positive stationary point `π / b`, with overshoot
`exp (-πζ / r)`.
See Åström and Murray, *Feedback Systems*, 2nd ed., §7.3, equations (7.22)–(7.25)
and Table 7.1. -/
theorem solution_and_overshoot {ω ζ : ℝ} (hω : 0 < ω) (hζ : 0 < ζ) (hζ₁ : ζ < 1) :
    let r := Real.sqrt (1 - ζ ^ 2)
    let b := frequency ω ζ
    let a := ζ * ω
    let x := response a b
    let v := velocity a b
    IsSolution ω ζ x v ∧
      (∀ y u : ℝ → ℝ, IsSolution ω ζ y u → EqOn y x (Ici 0) ∧ EqOn u v (Ici 0)) ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t = 1 - Real.exp (-a * t) * (Real.cos (b * t) + (ζ / r) * Real.sin (b * t)) ∧
        x t = 1 - (Real.exp (-a * t) / r) * Real.sin (b * t + Real.arccos ζ) ∧
        v t = (ω / r) * Real.exp (-a * t) * Real.sin (b * t)) ∧
      Tendsto x atTop (𝓝 1) ∧
      IsLeast {t : ℝ | 0 < t ∧ v t = 0} (Real.pi / b) ∧
      (Real.pi / b) ∈ Ici (0 : ℝ) ∧ IsMaxOn x (Ici 0) (Real.pi / b) ∧
      x (Real.pi / b) - 1 = Real.exp (-(Real.pi * ζ) / r) := by
  intro r b a x v
  have hb : 0 < b := frequency_pos hω hζ hζ₁
  have hr : 0 < r := sqrt_one_sub_sq_pos hζ hζ₁
  have ha : 0 < a := mul_pos hζ hω
  have hsol : IsSolution ω ζ x v := response_isSolution hω hζ hζ₁
  have hab : a / b = ζ / r := by
    change ζ * ω / frequency ω ζ = ζ / Real.sqrt (1 - ζ ^ 2)
    unfold frequency
    field_simp
  have hcoef : (a ^ 2 + b ^ 2) / b = ω / r := by
    change ((ζ * ω) ^ 2 + frequency ω ζ ^ 2) / frequency ω ζ = ω / Real.sqrt (1 - ζ ^ 2)
    have hr2 : Real.sqrt (1 - ζ ^ 2) ^ 2 = 1 - ζ ^ 2 := Real.sq_sqrt (by nlinarith)
    unfold frequency
    field_simp
    rw [hr2]
    ring
  refine ⟨hsol, fun y u hyu => eqOn_of_isSolution hω hζ hsol hyu, fun t _ => ⟨?_, ?_, ?_⟩, ?_,
    isLeast_positive_velocity_zero a hb, div_nonneg Real.pi_pos.le hb.le,
    isMaxOn_response hω hζ hζ₁, ?_⟩
  · change response a b t = _
    unfold response
    rw [hab]
  · exact response_eq_phase hω hζ hζ₁ t
  · change velocity a b t = _
    unfold velocity
    rw [hcoef]
  · have h1 : Tendsto (fun t => Real.exp (-a * t)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
      refine this.congr fun t => ?_
      simp [neg_mul]
    have hbd : IsBoundedUnder (· ≤ ·) atTop
        ((‖·‖) ∘ fun t => Real.cos (b * t) + a / b * Real.sin (b * t)) := by
      refine isBoundedUnder_of ⟨1 + |a / b|, fun t => ?_⟩
      simp only [Function.comp_apply, Real.norm_eq_abs]
      calc |Real.cos (b * t) + a / b * Real.sin (b * t)|
          ≤ |Real.cos (b * t)| + |a / b * Real.sin (b * t)| := abs_add_le _ _
        _ ≤ 1 + |a / b| * 1 := by
          rw [abs_mul]
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
        _ = 1 + |a / b| := by ring
    have h3 : Tendsto (fun t => 1 - Real.exp (-a * t) *
        (Real.cos (b * t) + a / b * Real.sin (b * t))) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.zero_mul_isBoundedUnder_le hbd)
    rw [sub_zero] at h3
    exact h3
  · change response a b (Real.pi / b) - 1 = _
    rw [response_at_pi_div a hb.ne']
    have : -a * (Real.pi / b) = -(Real.pi * ζ) / r := by
      change -(ζ * ω) * (Real.pi / frequency ω ζ) = -(Real.pi * ζ) / Real.sqrt (1 - ζ ^ 2)
      unfold frequency
      field_simp
    rw [this]
    ring

end ControlTheory.UnderdampedStep
