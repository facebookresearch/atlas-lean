/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.VanDerCorput.FirstDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Higher derivative tests for oscillatory integrals

At each step, take the extreme points of the compact set where the preceding derivative
is small. The mean value theorem bounds the distance between them. The lower-order
estimate applies on each complementary interval. Restricting a chain of continuous
derivatives keeps the original derivative values at each new endpoint.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory intervalIntegral
open scoped Interval

namespace VanDerCorput

section Split

variable {a b t : ℝ} {u v : ℝ → ℝ} {k : ℕ}

/-- Two points of the small-derivative set are at most twice the chosen scale apart. -/
private lemma width (ht : 0 < t) (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt u (v x) x)
    (hl : ∀ x ∈ Ioo a b, 1 ≤ t ^ (k + 1) * |v x|)
    (ha : t ^ k * |u a| ≤ 1) (hb : t ^ k * |u b| ≤ 1) :
    b - a ≤ 2 * t := by
  rcases hab.eq_or_lt with h | h
  · rw [h, sub_self]
    exact mul_nonneg zero_le_two ht.le
  obtain ⟨x, hx, hs⟩ := exists_hasDerivAt_eq_slope u v h hu hd
  have hm := hl x hx
  rw [hs, abs_div, abs_of_pos (sub_pos.mpr h), ← mul_div_assoc,
    le_div_iff₀ (sub_pos.mpr h), one_mul, pow_succ] at hm
  have hsub : |u b - u a| ≤ |u b| + |u a| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le (u b) (u a)
  have hle := mul_le_mul_of_nonneg_left hsub (pow_nonneg ht.le k)
  rw [mul_add] at hle
  calc
    b - a ≤ t ^ k * t * |u b - u a| := hm
    _ = t * (t ^ k * |u b - u a|) := by ring
    _ ≤ t * 2 := mul_le_mul_of_nonneg_left (by linarith only [ha, hb, hle]) ht.le
    _ = 2 * t := mul_comm _ _

/-- Outside a central interval of length at most `2 * t`, the preceding derivative
satisfies the lower bound for order `k`. The central interval may be empty in length. -/
private lemma split_interval (ht : 0 < t) (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt u (v x) x)
    (hl : ∀ x ∈ Ioo a b, 1 ≤ t ^ (k + 1) * |v x|) :
    ∃ c d : ℝ, a ≤ c ∧ c ≤ d ∧ d ≤ b ∧ d - c ≤ 2 * t ∧
      (∀ x ∈ Ioo a c, 1 ≤ t ^ k * |u x|) ∧ (∀ x ∈ Ioo d b, 1 ≤ t ^ k * |u x|) := by
  let S := {x ∈ Icc a b | t ^ k * |u x| ≤ 1}
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le (continuousOn_const.mul hu.abs) continuousOn_const)
    (fun _ hx => hx.1)
  by_cases h : S.Nonempty
  · obtain ⟨c, hc⟩ := hs.exists_isLeast h
    obtain ⟨d, hd'⟩ := hs.exists_isGreatest h
    have hsub := Ioo_subset_Ioo hc.1.1.1 hd'.1.1.2
    have hcd := hc.2 hd'.1
    have hw := width ht hcd (hu.mono (Icc_subset_Icc hc.1.1.1 hd'.1.1.2))
      (fun x hx => hd x (hsub hx)) (fun x hx => hl x (hsub hx)) hc.1.2 hd'.1.2
    refine ⟨c, d, hc.1.1.1, hcd, hd'.1.1.2, hw, ?_, ?_⟩
    · intro x hx
      exact le_of_not_gt fun hlt =>
        hx.2.not_ge (hc.2 ⟨⟨hx.1.le, hx.2.le.trans hc.1.1.2⟩, hlt.le⟩)
    · intro x hx
      exact le_of_not_gt fun hlt =>
        hx.1.not_ge (hd'.2 ⟨⟨hd'.1.1.1.trans hx.1.le, hx.2.le⟩, hlt.le⟩)
  · refine ⟨a, a, le_rfl, le_rfl, hab, by simpa using mul_nonneg zero_le_two ht.le,
      fun _ hx => (lt_asymm hx.1 hx.2).elim, ?_⟩
    intro x hx
    exact le_of_not_gt fun hlt => h ⟨x, mem_Icc_of_Ioo hx, hlt.le⟩

end Split

/-- The constants given by the recurrence starting at three. -/
def factor (k : ℕ) : ℝ := 5 * (2 : ℝ) ^ (k - 1) - 2

/-- Every coefficient in the estimate is positive. -/
lemma factor_pos (k : ℕ) : 0 < factor k := by
  have h : (1 : ℝ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
  unfold factor
  linarith only [h]

private lemma factor_succ {k : ℕ} (hk : 1 ≤ k) : factor (k + 1) = 2 * factor k + 2 := by
  have he : (2 : ℝ) ^ k = 2 ^ (k - 1) * 2 := by
    simpa only [Nat.sub_add_cancel hk] using pow_succ (2 : ℝ) (k - 1)
  unfold factor
  rw [Nat.add_sub_cancel, he]
  ring

/-- Continuous derivatives on the original closed interval, linked on its interior.
This description can be restricted to any smaller interval without recomputing derivatives. -/
structure Chain (F : ℕ → ℝ → ℝ) (k : ℕ) (a b : ℝ) : Prop where
  cont : ∀ i ≤ k, ContinuousOn (F i) (Icc a b)
  diff : ∀ i < k, ∀ x ∈ Ioo a b, HasDerivAt (F i) (F (i + 1) x) x

variable {k : ℕ} {a b t : ℝ} {F : ℕ → ℝ → ℝ}

/-- Restrict the derivative data to a subinterval and a lower order. -/
lemma Chain.restrict (h : Chain F k a b) {n : ℕ} (hn : n ≤ k)
    {c d : ℝ} (hc : a ≤ c) (hd : d ≤ b) : Chain F n c d :=
  ⟨fun i hi => (h.cont i (hi.trans hn)).mono (Icc_subset_Icc hc hd),
    fun i hi x hx => h.diff i (hi.trans_le hn) x (Ioo_subset_Ioo hc hd hx)⟩

private lemma closed_bound (hab : a < b) (h : ContinuousOn (F k) (Icc a b))
    (hl : ∀ x ∈ Ioo a b, 1 ≤ t ^ k * |F k x|) :
    ∀ x ∈ Icc a b, 1 ≤ t ^ k * |F k x| := by
  have hc : ContinuousOn (fun x => t ^ k * |F k x|) (closure (Ioo a b)) := by
    rw [closure_Ioo hab.ne]
    exact continuousOn_const.mul h.abs
  intro x hx
  exact le_on_closure hl continuousOn_const hc ((closure_Ioo hab.ne).symm ▸ hx)

private lemma Chain.previous_monotone (h : Chain F (k + 1) a b) (hab : a < b)
    (hl : ∀ x ∈ Ioo a b, 1 ≤ t ^ (k + 1) * |F (k + 1) x|) :
    MonotoneOn (F k) (Icc a b) ∨ AntitoneOn (F k) (Icc a b) := by
  have ht := h.cont _ le_rfl
  have hn (x) (hx : x ∈ Icc a b) : F (k + 1) x ≠ 0 := by
    intro he
    have := closed_bound hab ht hl x hx
    norm_num [he] at this
  have hc := h.cont k (Nat.le_succ k)
  have hd := h.diff k (Nat.lt_succ_self k)
  rcases constant_sign hab.le ht hn with hp | hn
  · left
    apply StrictMonoOn.monotoneOn
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc
    rw [interior_Icc]
    intro x hx
    rw [(hd x hx).deriv]
    exact hp x (mem_Icc_of_Ioo hx)
  · right
    apply StrictAntiOn.antitoneOn
    apply strictAntiOn_of_deriv_neg (convex_Icc a b) hc
    rw [interior_Icc]
    intro x hx
    rw [(hd x hx).deriv]
    exact hn x (mem_Icc_of_Ioo hx)

private lemma three_intervals {c d L : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hwidth : d - c ≤ 2 * t)
    (hleft : ‖∫ x in a..c, wave u x‖ ≤ L) (hright : ‖∫ x in d..b, wave u x‖ ≤ L) :
    ‖∫ x in a..b, wave u x‖ ≤ 2 * L + 2 * t := by
  have hmid : ‖∫ x in c..d, wave u x‖ ≤ 2 * t := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      fun x _ => (norm_wave u x).le).trans
    rwa [one_mul, abs_of_nonneg (sub_nonneg.mpr hcd)]
  have hi {x y} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      IntervalIntegrable (wave u) volume x y :=
    ((wave_continuousOn hu).mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
  rw [← integral_add_adjacent_intervals (hi le_rfl (hac.trans hcd) hdb)
    (hi (hac.trans hcd) hdb le_rfl),
    ← integral_add_adjacent_intervals (hi le_rfl hac (hcd.trans hdb)) (hi hac hcd hdb)]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  linarith only [hleft, hmid, hright]

/-- For `k ≥ 1` and `t > 0`, a continuous chain of derivatives on `[a, b]` with
`a ≤ b` and `1 ≤ t ^ k * |F k|` in the interior gives a kernel integral of norm at
most `factor k * t`. At order one, the derivative must be monotone in either direction.
The interior condition allows a cut at an endpoint. This scaled version is derived here. -/
theorem scaled_bound (hk : 1 ≤ k) (ht : 0 < t) (hab : a ≤ b) (h : Chain F k a b)
    (hl : ∀ x ∈ Ioo a b, 1 ≤ t ^ k * |F k x|)
    (hm : k = 1 → MonotoneOn (F 1) (Icc a b) ∨ AntitoneOn (F 1) (Icc a b)) :
    ‖∫ x in a..b, wave (F 0) x‖ ≤ factor k * t := by
  induction k, hk using Nat.le_induction generalizing a b with
  | base =>
    rcases hab.eq_or_lt with he | he
    · rw [he, integral_same, norm_zero]
      exact mul_nonneg (factor_pos _).le ht.le
    have hv := h.cont 1 le_rfl
    have hl' := closed_bound he hv hl
    simp only [pow_one] at hl'
    apply (first_derivative hab (h.cont 0 (Nat.zero_le _)) hv (h.diff 0 (by decide))
      (hm rfl) hl').trans
    exact mul_le_mul_of_nonneg_right (by norm_num [factor]) ht.le
  | succ k hk ih =>
    rcases hab.eq_or_lt with he | he
    · rw [he, integral_same, norm_zero]
      exact mul_nonneg (factor_pos _).le ht.le
    have hs := h.previous_monotone he hl
    obtain ⟨c, d, hac, hcd, hdb, hw, hl₁, hl₂⟩ := split_interval ht hab
      (h.cont k (Nat.le_succ k)) (h.diff k (Nat.lt_succ_self k)) hl
    have hm' {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) (heq : k = 1) :
        MonotoneOn (F 1) (Icc x y) ∨ AntitoneOn (F 1) (Icc x y) := by
      rw [← heq]
      exact hs.imp (fun H => H.mono (Icc_subset_Icc hx hy))
        (fun H => H.mono (Icc_subset_Icc hx hy))
    have hl' := ih hac (h.restrict (Nat.le_succ k) le_rfl (hcd.trans hdb)) hl₁
      (hm' le_rfl (hcd.trans hdb))
    have hr' := ih hdb (h.restrict (Nat.le_succ k) (hac.trans hcd) le_rfl) hl₂
      (hm' (hac.trans hcd) le_rfl)
    rw [factor_succ hk, add_mul, mul_assoc]
    exact three_intervals (h.cont 0 (Nat.zero_le _)) hac hcd hdb hw hl' hr'

end VanDerCorput
