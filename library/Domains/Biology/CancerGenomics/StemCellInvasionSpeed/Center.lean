/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StemCellInvasionSpeed.HeatTail
public import Domains.Biology.CancerGenomics.StemCellInvasionSpeed.Speed
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Propagation of the half level

A linear exponential bounds the position from above. For each positive speed below the
linear speed, the shot from rest at height `3/4` has a compactly supported positive part
that can be translated beneath the initial datum. The full shot solves the equation for
the extended reaction, so no regularity at a cut endpoint is needed.
-/

open Set Filter Topology

namespace Domains.Biology.CancerGenomics.StemCellInvasionSpeed

noncomputable section

variable {P : Law} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {c t s x : ℝ} {V : Shot P c}

/-- Translate the entire shooting trajectory with displacement `s` and speed `c`. -/
@[expose] public def Shot.wave (V : Shot P c) (s x t : ℝ) := V.u (x - (s + c * t))

/-- The translated height is continuous jointly in space and time. -/
public theorem Shot.wave_cont (V : Shot P c) (s : ℝ) :
    Continuous (fun p : ℝ × ℝ => V.wave s p.1 p.2) := by
  have h : Continuous V.u := V.continuous.fst
  exact h.comp (show Continuous (fun p : ℝ × ℝ => p.1 - (s + c * p.2)) by fun_prop)

/-- Translating a trajectory at its own speed gives a solution of the equation for the
extended reaction, even where the height is outside the unit interval. -/
public theorem Shot.wave_eq (V : Shot P c) (s x t : ℝ) :
    Parabolic (V.wave s) P.d x t (P.f (V.wave s x t)) := by
  let z := x - (s + c * t)
  have hd := P.hd
  refine ⟨-((P.f (V.u z) - c * V.p z) / P.d), ?_, ?_⟩
  · refine ⟨fun y => -V.p (y - (s + c * t)), Eventually.of_forall fun y => ?_, ?_⟩
    · exact (V.du _).comp_sub_const _ _
    · exact ((V.dp z).comp_sub_const x (s + c * t)).neg
  · have h := (V.du z).comp t (((hasDerivAt_id' t).const_mul c).const_add s |>.const_sub x)
    convert h using 1
    · rfl
    change P.d * -((P.f (V.u z) - c * V.p z) / P.d) + P.f (V.u z) = _
    field_simp
    ring

/-- On a space-time set with nonnegative times and strictly positive interior times, the
wave minus the solution satisfies `LinearOn` with coefficient bounded above by `P.L` if
the wave takes values in `[0,1]` there. -/
public theorem Evolution.wave_difference (hu : Evolution P u₀ u) (V : Shot P c) (s : ℝ)
    {S : Set (ℝ × ℝ)} (ht : ∀ x t, (x, t) ∈ S → 0 ≤ t)
    (hi : ∀ x t, S ∈ 𝓝 (x, t) → 0 < t) (hv : ∀ x t, (x, t) ∈ S → V.wave s x t ∈ Icc (0 : ℝ) 1) :
    LinearOn S P.d P.L (fun x t => V.wave s x t - u x t) := by
  constructor
  · exact (V.wave_cont s).continuousOn.sub
      (ContinuousOn.mono hu.cont fun p hp => ⟨trivial, ht _ _ hp⟩)
  · refine ⟨1, fun x t h => ?_⟩
    obtain ⟨h₁, h₂⟩ := hv x t h
    obtain ⟨h₃, h₄⟩ := hu.range x t (ht _ _ h)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro x t hx _
  obtain ⟨q, hq, dt⟩ := (V.wave_eq s x t).sub (hu.equation x t (hi x t hx))
  obtain ⟨b, hb, he⟩ := P.secant (V.wave s x t) (u x t)
  rw [he] at dt
  exact ⟨q, b, (le_abs_self b).trans hb, hq, dt⟩

private def E (P : Law) (X x t : ℝ) := Real.exp (-P.k * (x - (X + P.speed * t)))

private theorem exponential_eq (P : Law) (X x t : ℝ) :
    Parabolic (E P X) P.d x t (P.r * E P X x t) := by
  have dx (z : ℝ) : HasDerivAt (fun y => E P X y t) (E P X z t * -P.k) z := by
    simpa only [mul_one] using! (((hasDerivAt_id' z).sub_const (X + P.speed * t)).const_mul
      (-P.k)).exp
  refine ⟨E P X x t * -P.k * -P.k, ⟨_, Eventually.of_forall dx, (dx x).mul_const _⟩, ?_⟩
  have dt := ((((hasDerivAt_id' t).const_mul P.speed).const_add X).const_sub x).const_mul (-P.k)
  convert dt.exp using 1
  · rfl
  unfold E Law.speed
  rw [← P.scale]
  ring

namespace Evolution

/-- On and ahead of a line with speed `P.speed` and a fixed offset, the solution is strictly
below one half at every nonnegative time. -/
public theorem upper (hu : Evolution P u₀ u) :
    ∃ B : ℝ, ∀ x t, 0 ≤ t → B + P.speed * t ≤ x → u x t < 1 / 2 := by
  obtain ⟨X, hx⟩ := hu.data.2.2.2.2
  have hk := P.hk
  have h₀ (x : ℝ) : u x 0 ≤ E P X x 0 := by
    rcases le_or_gt x X with h | h
    · apply (hu.range x 0 le_rfl).2.trans
      unfold E
      rw [Real.one_le_exp_iff, mul_zero, add_zero]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hk.le) (sub_nonpos.mpr h)
    · rw [hu.initial, hx x h]; exact (Real.exp_pos _).le
  have hc : OnHalf (E P X) := by unfold OnHalf E; fun_prop
  have hb (T : ℝ) : ∃ M : ℝ, ∀ z t, 0 ≤ t → t ≤ T → u z t - E P X z t ≤ M :=
    ⟨1, fun z t ht _ => (sub_le_self _ (Real.exp_pos _).le).trans (hu.range z t ht).2⟩
  have bound (x t : ℝ) (ht : 0 ≤ t) : u x t ≤ E P X x t := by
    refine compare_half P.hd P.hr.le hu.cont hc h₀ hb ?_ x t ht
    intro z s hs _
    exact ⟨_, _, hu.equation z s hs, exponential_eq P X z s, by
      linarith only [P.upper _ (hu.range z s hs.le).1]⟩
  refine ⟨X + 2 / P.k, fun x t ht hl => (bound x t ht).trans_lt ?_⟩
  have h : 2 ≤ P.k * (x - (X + P.speed * t)) := by
    rw [mul_comm, ← div_le_iff₀ hk]; linarith
  unfold E
  rw [neg_mul, Real.exp_neg, inv_eq_one_div]
  have hex := Real.add_one_le_exp (P.k * (x - (X + P.speed * t)))
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

private theorem below_initial (hu : Evolution P u₀ u) (h : V.Starts)
    (hc : 0 < c) (hl : c < P.speed) (h₀ : V.p 0 = 0) : ∃ s : ℝ, ∀ x, V.wave s x 0 ≤ u x 0 := by
  obtain ⟨r, hr, he⟩ := h.right_zero hc hl
  have hb : V.u 0 < 1 := (h.2.resolve_right fun e => e.2.ne' h₀).1
  obtain ⟨X, hx⟩ := eventually_atBot.mp (hu.data.2.2.2.1.eventually_const_lt hb)
  refine ⟨X - r, fun x => ?_⟩
  rw [Shot.wave, mul_zero, add_zero, hu.initial]
  rcases le_total x X with hlt | hlt
  · apply le_trans _ (hx x hlt).le
    rcases le_total (x - (X - r)) 0 with h₁ | h₁
    · exact (h.increasing h₀).monotoneOn h₁ self_mem_Iic h₁
    · exact h.decreasing.antitoneOn self_mem_Ici h₁ h₁
  · have hz : r ≤ x - (X - r) := by linarith
    exact (h.decreasing.antitoneOn hr.le (hr.le.trans hz) hz).trans
      (he.trans_le (hu.data.2.2.1 x).1)

/-- For each positive speed below `P.speed`, some line of that speed has solution values
strictly above one half at all nonnegative times. -/
public theorem lower (hu : Evolution P u₀ u) (hc : 0 < c) (hl : c < P.speed) :
    ∃ s : ℝ, ∀ t ≥ 0, 1 / 2 < u (s + c * t) t := by
  obtain ⟨V, hV, hp⟩ := Shot.exists_shot P c (3 / 4) 0
  have h : V.Starts := ⟨by rw [hV]; norm_num, Or.inl ⟨by rw [hV]; norm_num, hp⟩⟩
  obtain ⟨s, hs⟩ := hu.below_initial h hc hl hp
  have hb (T : ℝ) : ∃ M : ℝ, ∀ z t, 0 ≤ t → t ≤ T → V.wave s z t - u z t ≤ M := by
    refine ⟨1, fun z t ht _ => (sub_le_self _ (hu.range z t ht).1).trans ?_⟩
    unfold Shot.wave
    rcases le_total (z - (s + c * t)) 0 with h₁ | h₁
    · exact ((h.increasing hp).monotoneOn h₁ self_mem_Iic h₁).trans h.initial_u
    · exact h.u_le_one h₁
  refine ⟨s, fun t ht => ?_⟩
  have hle : V.wave s (s + c * t) t ≤ u (s + c * t) t := by
    refine compare_half (u := V.wave s) P.hd P.L.coe_nonneg (V.wave_cont s).continuousOn
      hu.cont hs hb ?_ _ _ ht
    intro z a ha lt
    obtain ⟨b, hb, he⟩ := P.secant (V.wave s z a) (u z a)
    exact ⟨_, _, V.wave_eq s z a, hu.equation z a ha, he.trans_le
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb) (sub_nonneg.mpr lt.le))⟩
  rw [Shot.wave, sub_self] at hle
  exact h.1.trans_le hle

/-- A position marking the half level for all nonnegative times, with asymptotic velocity
equal to the linear speed. -/
public theorem center (hu : Evolution P u₀ u) :
    ∃ m : ℝ → ℝ, (∀ t ≥ 0, u (m t) t = 1 / 2) ∧
      Tendsto (fun t => m t / t) atTop (𝓝 P.speed) := by
  obtain ⟨B, hB⟩ := hu.upper
  have level (t : ℝ) : ∃ x : ℝ, 0 ≤ t → u x t = 1 / 2 := by
    by_cases ht : 0 ≤ t
    · obtain ⟨y, hy⟩ := ((hu.left ht).eventually_const_lt (show (1 : ℝ) / 2 < 1 by norm_num)).exists
      obtain ⟨x, hx⟩ := intermediate_value_univ (B + P.speed * t) y (hu.continuous ht)
        (show (1 : ℝ) / 2 ∈ Icc _ _ from ⟨(hB _ _ ht le_rfl).le, hy.le⟩)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose m hm using level
  have lim (b c : ℝ) : Tendsto (fun t : ℝ => (b + c * t) / t) atTop (𝓝 c) := by
    have he : Tendsto (fun t : ℝ => b / t) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := b)).div_atTop tendsto_id
    have hf := he.add_const c
    rw [zero_add] at hf
    apply hf.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [add_div, mul_div_cancel_right₀ _ ht.ne']
  refine ⟨m, hm, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    obtain ⟨c, h₁, h₂⟩ := exists_between (max_lt ha P.speed_pos)
    obtain ⟨s, hs⟩ := hu.lower (max_lt_iff.mp h₁).2 h₂
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (lim s c).eventually_const_lt (max_lt_iff.mp h₁).1] with t ht h
    apply h.trans_le
    apply div_le_div_of_nonneg_right _ ht.le
    by_contra! he
    have hv : u (s + c * t) t ≤ u (m t) t := hu.antitone ht.le he.le
    exact (hs t ht.le).not_ge (hv.trans (hm t ht.le).le)
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ), (lim B P.speed).eventually_lt_const ha]
      with t ht h
    have le : m t ≤ B + P.speed * t := by
      by_contra! he
      exact (hB (m t) t ht.le he.le).ne (hm t ht.le)
    exact (div_le_div_of_nonneg_right le ht.le).trans_lt h

end Evolution

end

end Domains.Biology.CancerGenomics.StemCellInvasionSpeed
