/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.InputToStateStability.Flow
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A locally Lipschitz value function with a short-time estimate

Take the supremum of exponentially weighted deviations outside a ball of radius `δ`.
Uniform attraction bounds the relevant times on bounded sets of initial states.
We compare the value along a short straight step with the value along a trajectory.
The estimate is uniform over nearby starting points, which will allow convolution.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory WantedExt.Physics
open scoped NNReal Interval

namespace InputToStateStability

variable {n m : ℕ} {g : System n m} {d : ℝ → Space m} {x₀ : Space n} {x : ℝ → Space n}
  {A : ℝ → ℝ} {δ : ℝ}

/-- Rewards along all admissible trajectories from a fixed state. -/
def rewards (g : System n m) (δ : ℝ) (x₀ : Space n) : Set ℝ :=
  {v | ∃ (d : ℝ → Space m) (x : ℝ → Space n) (t : ℝ),
    Signal d ∧ Flow g x₀ d x ∧ 0 ≤ t ∧ v = Real.exp t * max 0 (‖x t‖ - δ)}

/-- Weight future deviations exponentially. Uniform attraction makes the
effective horizon finite on every bounded ball of initial states. -/
def value (g : System n m) (δ : ℝ) (x₀ : Space n) : ℝ := sSup (rewards g δ x₀)

theorem constant_signal {u : Space m} (hu : ‖u‖ ≤ 1) : Signal (fun _ => u) :=
  ⟨measurable_const, fun _ => hu⟩

theorem Stable.initial_reward (h : Stable g A) (δ : ℝ) (x₀ : Space n) :
    max 0 (‖x₀‖ - δ) ∈ rewards g δ x₀ := by
  have hd := constant_signal (u := (0 : Space m)) (by simp)
  obtain ⟨x, hx⟩ := h.exists_flow x₀ hd
  exact ⟨_, x, 0, hd, hx, le_rfl, by simp [hx.initial]⟩

theorem Stable.bounded_rewards (h : Stable g A) (hδ : 0 < δ) (x₀ : Space n) :
    BddAbove (rewards g δ x₀) := by
  let R := ‖x₀‖ + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have hx₀ : ‖x₀‖ ≤ R := (lt_add_one _).le
  obtain ⟨T, _, hT⟩ := h.attract R δ hR hδ
  have hA := h.comparison.1.2.2.2 _ hR.le
  refine ⟨Real.exp T * A R, ?_⟩
  rintro _ ⟨d, x, t, hd, hx, ht, rfl⟩
  rcases le_total t T with htT | hTt
  · exact mul_le_mul (Real.exp_le_exp.mpr htT)
      (max_le hA ((sub_le_self _ hδ.le).trans (h.bound_of_initial hx₀ hd hx ht)))
      (le_max_left _ _) (Real.exp_pos _).le
  · have hlt := hT x₀ d x t hx₀ ht hd.unit (hx.segment t) t ⟨hTt, le_rfl⟩
    rw [max_eq_left (sub_nonpos.mpr hlt.le), mul_zero]
    exact mul_nonneg (Real.exp_pos _).le hA

theorem Stable.value_lower (h : Stable g A) (hδ : 0 < δ) (x₀ : Space n) :
    max 0 (‖x₀‖ - δ) ≤ value g δ x₀ :=
  le_csSup (h.bounded_rewards hδ _) (h.initial_reward _ _)

theorem Stable.value_zero (h : Stable g A) (hδ : 0 < δ) (hx₀ : A ‖x₀‖ ≤ δ) :
    value g δ x₀ = 0 := by
  refine le_antisymm (csSup_le ⟨_, h.initial_reward _ _⟩ ?_)
    ((le_max_left _ _).trans (h.value_lower hδ x₀))
  rintro _ ⟨d, x, t, hd, hx, ht, rfl⟩
  have hle := (h.bound_of_initial le_rfl hd hx ht).trans hx₀
  rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]

/-- Concatenation gives exponential decay of the future reward. -/
theorem Stable.value_decay (h : Stable g A) (hδ : 0 < δ)
    (hd : Signal d) (hx : Flow g x₀ d x) {τ : ℝ} (hτ : 0 ≤ τ) :
    value g δ (x τ) ≤ Real.exp (-τ) * value g δ x₀ := by
  apply csSup_le ⟨_, h.initial_reward _ _⟩
  rintro _ ⟨e, y, t, he, hy, ht, rfl⟩
  obtain ⟨v, z, hv, hz, heq⟩ := hx.followed_by hd hτ hy he
  rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
  exact le_csSup (h.bounded_rewards hδ _) ⟨v, z, τ + t, hv, hz, add_nonneg hτ ht,
    by rw [heq t ht]⟩

/-- Compare trajectories only up to the common attraction time. -/
theorem Stable.value_lipschitz (h : Stable g A) (hδ : 0 < δ) {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (value g δ) (closedBall 0 R) := by
  obtain ⟨T, _, hT⟩ := h.attract R δ hR hδ
  obtain ⟨L, hL, hcomp⟩ := h.compare (T := T) hR.le
  let K : ℝ≥0 := ⟨Real.exp T * L, mul_nonneg (Real.exp_pos _).le hL⟩
  have hone (x₀ y₀ : Space n) (hx₀ : ‖x₀‖ ≤ R) (hy₀ : ‖y₀‖ ≤ R) :
      value g δ x₀ ≤ value g δ y₀ + (K : ℝ) * dist x₀ y₀ := by
    apply csSup_le ⟨_, h.initial_reward _ _⟩
    rintro _ ⟨d, x, t, hd, hx, ht, rfl⟩
    rcases le_total t T with htT | hTt
    · obtain ⟨y, hy⟩ := h.exists_flow y₀ hd
      have he := hcomp x₀ y₀ d x y hx₀ hy₀ hd hx hy t ⟨ht, htT⟩
      have hdist : ‖x t‖ ≤ ‖y t‖ + L * dist x₀ y₀ := by
        have hn := norm_sub_norm_le (x t) (y t)
        rw [← dist_eq_norm] at hn
        linarith only [hn, he]
      have hmax : max 0 (‖x t‖ - δ) ≤ max 0 (‖y t‖ - δ) + L * dist x₀ y₀ := by
        exact max_le (add_nonneg (le_max_left _ _) (mul_nonneg hL dist_nonneg))
          (by linarith only [hdist, le_max_right (0 : ℝ) (‖y t‖ - δ)])
      apply (mul_le_mul_of_nonneg_left hmax (Real.exp_pos _).le).trans
      rw [mul_add]
      refine add_le_add (le_csSup (h.bounded_rewards hδ _) ⟨d, y, t, hd, hy, ht, rfl⟩) ?_
      change _ ≤ Real.exp T * L * dist x₀ y₀
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htT) (mul_nonneg hL dist_nonneg)
    · have hlt := hT x₀ d x t hx₀ ht hd.unit (hx.segment t) t ⟨hTt, le_rfl⟩
      rw [max_eq_left (sub_nonpos.mpr hlt.le), mul_zero]
      exact add_nonneg ((le_max_left _ _).trans (h.value_lower hδ _))
        (mul_nonneg K.coe_nonneg dist_nonneg)
  refine ⟨K, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hxr := mem_closedBall_zero_iff.mp hx
  have hyr := mem_closedBall_zero_iff.mp hy
  have hxy := hone x y hxr hyr
  have hyx := hone y x hyr hxr
  rw [dist_comm y x] at hyx
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith only [hxy, hyx]

theorem Stable.value_continuous (h : Stable g A) (hδ : 0 < δ) : Continuous (value g δ) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨_, hK⟩ := h.value_lipschitz hδ (show 0 < ‖x‖ + 1 by positivity)
  exact hK.continuousOn.continuousAt
    (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr (lt_add_one _)))

/-! ## First-order estimate in a fixed direction -/

private lemma Flow.direction_error (hx : Flow g x₀ d x) {t B : ℝ} (ht : 0 ≤ t)
    (v : Space n) (h : ∀ s ∈ Ioc 0 t, dist (g (x s, d s)) v ≤ B) :
    dist (x t) (x₀ + t • v) ≤ B * t := by
  have hconst : (∫ _s in (0 : ℝ)..t, v) = t • v := by simp
  rw [(hx.2 t ht).2, dist_add_left, dist_eq_norm, ← hconst,
    ← intervalIntegral.integral_sub (hx.2 t ht).1 intervalIntegrable_const]
  have hb : ∀ s ∈ Ι 0 t, ‖g (x s, d s) - v‖ ≤ B := by
    rw [uIoc_of_le ht]
    simpa only [dist_eq_norm] using h
  simpa only [sub_zero, abs_of_nonneg ht] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb

private lemma small_parameter {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ C * ρ ≤ ε := by
  have hcp := add_pos_of_nonneg_of_pos hc one_pos
  let ρ := min 1 (ε / (C + 1))
  have hp : 0 < ρ := lt_min one_pos (div_pos he hcp)
  refine ⟨ρ, hp, min_le_left _ _, ?_⟩
  have hb : ρ * (C + 1) ≤ ε := (le_div_iff₀ hcp).mp (min_le_right _ _)
  linarith only [hb, hp]

/-- For nearby initial states y, move for a short time in the same direction
g(x,d). The value then decays up to an error arbitrarily small relative to time. -/
theorem Stable.euler_estimate (h : Stable g A) (hδ : 0 < δ) {R ε : ℝ}
    (hR : 0 ≤ R) (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (x : Space n) (u : Space m) (y : Space n),
        ‖x‖ ≤ R → ‖u‖ ≤ 1 → dist y x ≤ ρ → ∀ t ∈ Icc 0 ρ,
        value g δ (y + t • g (x, u)) ≤ Real.exp (-t) * value g δ y + ε * t := by
  let P := R + 1
  have hP : 0 < P := add_pos_of_nonneg_of_pos hR one_pos
  let Q := P + A P
  have hAP := h.comparison.1.2.2.2 _ hP.le
  have hQ : 0 < Q := add_pos_of_pos_of_nonneg hP hAP
  obtain ⟨K, hK⟩ := h.lip Q hQ.le
  let M := (K : ℝ) * Q
  have hM : 0 ≤ M := mul_nonneg K.coe_nonneg hQ.le
  have hfield (w : Space n) (u : Space m) (hw : ‖w‖ ≤ Q) (hu : ‖u‖ ≤ 1) :
      ‖g (w, u)‖ ≤ M := by
    have hh := (hK _ hu).dist_le_mul w (mem_closedBall_zero_iff.mpr hw) 0
      (mem_closedBall_self hQ.le)
    rw [h.origin u hu, dist_zero_right, dist_zero_right] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hw K.coe_nonneg)
  obtain ⟨L, hL⟩ := h.value_lipschitz hδ (add_pos_of_pos_of_nonneg hQ hM)
  let C := (L : ℝ) * ((K : ℝ) * (M + 1))
  have hC : 0 ≤ C := mul_nonneg L.coe_nonneg
    (mul_nonneg K.coe_nonneg (add_nonneg hM zero_le_one))
  obtain ⟨ρ, hρ, hρ1, hsmall⟩ := small_parameter hC he
  refine ⟨ρ, hρ, hρ1, ?_⟩
  intro x u y hx hu hy t ht
  have hyP : ‖y‖ ≤ P := by
    have hdiff := norm_sub_norm_le y x
    rw [← dist_eq_norm] at hdiff
    unfold P
    linarith only [hdiff, hy, hx, hρ1]
  have hPQ : P ≤ Q := le_add_of_nonneg_right hAP
  have hxQ : ‖x‖ ≤ Q := hx.trans ((le_add_of_nonneg_right zero_le_one).trans hPQ)
  have hs := constant_signal hu
  obtain ⟨z, hz⟩ := h.exists_flow y hs
  have hzb (s : ℝ) (hs' : 0 ≤ s) : ‖z s‖ ≤ Q :=
    (h.bound_of_initial hyP hs hz hs').trans (le_add_of_nonneg_left hP.le)
  have hmove (s : ℝ) (hs' : 0 ≤ s) : dist (z s) y ≤ M * s := by
    have hh := hz.direction_error (B := M) hs' 0 fun σ hσ => by
      rw [dist_zero_right]
      exact hfield _ _ (hzb σ hσ.1.le) hu
    simpa only [smul_zero, add_zero] using hh
  have hstep : dist (z t) (y + t • g (x, u)) ≤ K * ((M + 1) * ρ) * t := by
    apply hz.direction_error ht.1
    intro s hs'
    apply ((hK _ hu).dist_le_mul _ (mem_closedBall_zero_iff.mpr (hzb _ hs'.1.le))
      _ (mem_closedBall_zero_iff.mpr hxQ)).trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    apply (dist_triangle (z s) y x).trans
    rw [add_mul, one_mul]
    exact add_le_add ((hmove s hs'.1.le).trans
      (mul_le_mul_of_nonneg_left (hs'.2.trans ht.2) hM)) hy
  have hxstep : ‖y + t • g (x, u)‖ ≤ Q + M := by
    apply (norm_add_le _ _).trans
    apply add_le_add (hyP.trans hPQ)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ht.2.trans hρ1)).trans (hfield _ _ hxQ hu)
  have hl := hL.dist_le_mul (z t)
    (mem_closedBall_zero_iff.mpr ((hzb t ht.1).trans (le_add_of_nonneg_right hM))) _
    (mem_closedBall_zero_iff.mpr hxstep)
  have he' : (L : ℝ) * dist (z t) (y + t • g (x, u)) ≤ ε * t := by
    apply (mul_le_mul_of_nonneg_left hstep L.coe_nonneg).trans
    convert mul_le_mul_of_nonneg_right hsmall ht.1 using 1
    unfold C
    ring
  rw [Real.dist_eq] at hl
  linarith only [(abs_le.mp (hl.trans he')).1, h.value_decay hδ hs hz ht.1]

end InputToStateStability
