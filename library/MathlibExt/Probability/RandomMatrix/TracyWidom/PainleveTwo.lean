/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
import MathlibExt.Probability.RandomMatrix.TracyWidom.EdgeEstimates

/-!
# The Hastings–McLeod solution of Painlevé II

## Main definitions

* `HastingsMcLeod` : the solutions `q` of `q'' = s q + 2 q³` with the asymptotics of the Airy
  function at `+∞`.
* `twExponent` : the exponent `∫ₛ^∞ (q(x) + (x - s) q(x)²) dx` in the Tracy–Widom distribution
  function of order one.

## Main results

* `painleve_unique` : two decaying positive solutions with the same leading behaviour at `+∞` agree
  for large arguments.
* `HastingsMcLeod.integrableOn_combined`, `HastingsMcLeod.hasDerivAt_twExponent` : integrability
  and derivative of the exponent.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MathlibExt.Probability.TracyWidom

noncomputable section

/-- Let `r` be bounded by `m0` on `[S, ∞)`. If every bound `|r| ≤ m` on `[S, ∞)` with `m ≥ 0`
implies `|r| ≤ m / 2` there, then `r` vanishes on `[S, ∞)`. -/
lemma eq_zero_of_contraction {r : ℝ → ℝ} {S m0 : ℝ} (hm0 : 0 ≤ m0) (h0 : ∀ s, S ≤ s → |r s| ≤ m0)
    (hstep : ∀ m, 0 ≤ m → (∀ s, S ≤ s → |r s| ≤ m) → ∀ s, S ≤ s → |r s| ≤ m / 2) :
    ∀ s, S ≤ s → r s = 0 := by
  have h1 : ∀ n : ℕ, ∀ s, S ≤ s → |r s| ≤ m0 / 2 ^ n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      intro s hs
      have := hstep _ (by positivity) ih s hs
      rwa [div_div, ← pow_succ] at this
  intro s hs
  have h2 : Tendsto (fun n : ℕ => m0 / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h3 : |r s| ≤ 0 := ge_of_tendsto' h2 fun n => h1 n s hs
  exact abs_nonpos_iff.1 h3

/-- If `f` has the derivative `f'(s)` with `|f'(s)| ≤ C e^{-s}` for `s ≥ s₁` and `f → 0` at `+∞`,
then `|f(s₁)| ≤ C e^{-s₁}`. -/
lemma abs_le_exp_of_abs_deriv_le {f f' : ℝ → ℝ} {s₁ C : ℝ}
    (hf : ∀ s, s₁ ≤ s → HasDerivAt f (f' s) s) (h0 : ∀ s, s₁ ≤ s → |f' s| ≤ C * Real.exp (-s))
    (hlim : Tendsto f atTop (𝓝 0)) : |f s₁| ≤ C * Real.exp (-s₁) := by
  have h1 := le_add_exp_of_deriv_ge hf (fun s hs => (abs_le.1 (h0 s hs)).1) hlim
  have h2 := ge_sub_exp_of_deriv_le hf (fun s hs => (abs_le.1 (h0 s hs)).2) hlim
  rw [abs_le]; constructor <;> linarith

/-- For every real `C` and every `η > 0`, `C e^{-s} ≤ η` for all large `s`. -/
lemma eventually_exp_neg_le (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s : ℝ in atTop, C * Real.exp (-s) ≤ η :=
  ((tendsto_exp_neg C).eventually (gt_mem_nhds hη)).mono fun _ h => h.le

/-- **Uniqueness of the decaying solution of Painlevé II.** For `i = 1, 2` let `qᵢ' = pᵢ` and
`pᵢ'(s) = s qᵢ(s) + 2 qᵢ(s)³` on `(S, ∞)`, with `qᵢ(s) ≤ C e^{-s}` and `|pᵢ| ≤ M` there, and let
`q₁ > 0`, `q₂ ≥ 0` and `p₁ ≤ 0` on `(S, ∞)`. If `q₂ / q₁ → 1` at `+∞`, then `q₂ = q₁` and `p₂ = p₁`
for all large arguments. -/
theorem painleve_unique {q₁ p₁ q₂ p₂ : ℝ → ℝ} {S C M : ℝ}
    (h1q : ∀ s, S < s → HasDerivAt q₁ (p₁ s) s)
    (h1p : ∀ s, S < s → HasDerivAt p₁ (s * q₁ s + 2 * q₁ s ^ 3) s)
    (h2q : ∀ s, S < s → HasDerivAt q₂ (p₂ s) s)
    (h2p : ∀ s, S < s → HasDerivAt p₂ (s * q₂ s + 2 * q₂ s ^ 3) s)
    (pos1 : ∀ s, S < s → 0 < q₁ s) (pos2 : ∀ s, S < s → 0 ≤ q₂ s)
    (b1 : ∀ s, S < s → q₁ s ≤ C * Real.exp (-s)) (b2 : ∀ s, S < s → q₂ s ≤ C * Real.exp (-s))
    (np1 : ∀ s, S < s → p₁ s ≤ 0) (bp1 : ∀ s, S < s → |p₁ s| ≤ M) (bp2 : ∀ s, S < s → |p₂ s| ≤ M)
    (hr : Tendsto (fun s => q₂ s / q₁ s) atTop (𝓝 1)) :
    ∀ᶠ s in atTop, q₂ s = q₁ s ∧ p₂ s = p₁ s := by
  have hC : 0 ≤ C := by
    have h1 := (pos1 (S + 1) (by linarith)).trans_le (b1 (S + 1) (by linarith))
    exact (pos_of_mul_pos_left h1 (Real.exp_pos _).le).le
  -- the logarithmic difference and the Wronskian
  set r : ℝ → ℝ := fun s => q₂ s / q₁ s - 1 with hrdef
  set W : ℝ → ℝ := fun s => q₁ s * p₂ s - p₁ s * q₂ s with hW
  have hrd : ∀ s, S < s → HasDerivAt r (W s / q₁ s ^ 2) s := by
    intro s hs
    have h1 := pos1 s hs
    refine (((h2q s hs).fun_div (h1q s hs) h1.ne').sub_const 1).congr_deriv ?_
    simp only [hW]; ring
  have hWd : ∀ s, S < s → HasDerivAt W (2 * q₁ s ^ 2 * r s * (q₁ s * q₂ s + q₂ s ^ 2)) s := by
    intro s hs
    have h1 := pos1 s hs
    refine (((h1q s hs).fun_mul (h2p s hs)).fun_sub ((h1p s hs).fun_mul (h2q s hs))).congr_deriv ?_
    simp only [hrdef]; field_simp; ring
  have hq1 : Tendsto q₁ atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_exp_neg C)
    · filter_upwards [eventually_gt_atTop S] with s hs using (pos1 s hs).le
    · filter_upwards [eventually_gt_atTop S] with s hs using b1 s hs
  have hq2 : Tendsto q₂ atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_exp_neg C)
    · filter_upwards [eventually_gt_atTop S] with s hs using pos2 s hs
    · filter_upwards [eventually_gt_atTop S] with s hs using b2 s hs
  have hWlim : Tendsto W atTop (𝓝 0) := by
    have hbd : Tendsto (fun s => M * q₁ s + M * q₂ s) atTop (𝓝 0) := by
      simpa using (hq1.const_mul M).add (hq2.const_mul M)
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [eventually_gt_atTop S] with s hs
    have h1 := pos1 s hs; have h2 := pos2 s hs
    have h3 := bp1 s hs; have h4 := bp2 s hs
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos h1, abs_of_nonneg h2]
    nlinarith
  have hrlim : Tendsto r atTop (𝓝 0) := by simpa using hr.sub_const 1
  obtain ⟨S', hS'⟩ := eventually_atTop.1 ((eventually_exp_neg_le (4 * C ^ 2)
    (show (0:ℝ) < 1 / 2 by norm_num)).and ((hrlim.eventually (Metric.ball_mem_nhds 0 one_pos)).and
      ((eventually_gt_atTop S).and (eventually_ge_atTop 0))))
  have hzero : ∀ s, S' ≤ s → r s = 0 := by
    refine eq_zero_of_contraction (m0 := 1) zero_le_one (fun s hs => ?_) fun m hm hrm s hs => ?_
    · have := (hS' s hs).2.1
      rw [Real.dist_eq, sub_zero] at this
      exact this.le
    · -- a bound of the Wronskian
      have hWb : ∀ x, S' ≤ x → |W x| ≤ 4 * C ^ 2 * m * (q₁ x ^ 2 * Real.exp (-x)) := by
        intro x hx
        have hBd : ∀ y, S < y → HasDerivAt (fun y => 4 * C ^ 2 * m * (q₁ y ^ 2 * Real.exp (-y)))
            (4 * C ^ 2 * m * (2 * q₁ y * p₁ y * Real.exp (-y) - q₁ y ^ 2 * Real.exp (-y))) y := by
          intro y hy
          have h1 := (((h1q y hy).fun_pow 2).fun_mul ((hasDerivAt_neg y).exp)).const_mul
            (4 * C ^ 2 * m)
          refine h1.congr_deriv ?_
          push_cast; ring
        have hBlim : Tendsto (fun y => 4 * C ^ 2 * m * (q₁ y ^ 2 * Real.exp (-y))) atTop (𝓝 0) := by
          have := ((hq1.pow 2).mul (tendsto_exp_neg 1)).const_mul (4 * C ^ 2 * m)
          simpa using this
        have hcmp : ∀ y, S' ≤ y → |2 * q₁ y ^ 2 * r y * (q₁ y * q₂ y + q₂ y ^ 2)|
            ≤ -(4 * C ^ 2 * m * (2 * q₁ y * p₁ y * Real.exp (-y) - q₁ y ^ 2 * Real.exp (-y))) := by
          intro y hy
          obtain ⟨-, -, hyS, hy0⟩ := hS' y hy
          have h1 := pos1 y hyS; have h2 := pos2 y hyS
          have h3 := b1 y hyS; have h4 := b2 y hyS
          have h5 := np1 y hyS
          have he : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          have he0 := Real.exp_pos (-y)
          have h6 : q₁ y * q₂ y + q₂ y ^ 2 ≤ 2 * C ^ 2 * Real.exp (-y) := by
            have e1 : q₁ y * q₂ y ≤ (C * Real.exp (-y)) * (C * Real.exp (-y)) := by gcongr
            have e2 : q₂ y ^ 2 ≤ (C * Real.exp (-y)) ^ 2 := by gcongr
            have e3 : C ^ 2 * (Real.exp (-y) * Real.exp (-y)) ≤ C ^ 2 * (Real.exp (-y) * 1) := by
              gcongr
            nlinarith
          have h7 : 0 ≤ q₁ y * q₂ y + q₂ y ^ 2 := by positivity
          have h8 : 0 ≤ 4 * C ^ 2 * m * (2 * q₁ y * -p₁ y * Real.exp (-y)) := by
            have : 0 ≤ -p₁ y := by linarith
            positivity
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * q₁ y ^ 2),
            abs_of_nonneg h7]
          calc 2 * q₁ y ^ 2 * |r y| * (q₁ y * q₂ y + q₂ y ^ 2)
              ≤ 2 * q₁ y ^ 2 * m * (2 * C ^ 2 * Real.exp (-y)) := by
                gcongr; exact hrm y hy
            _ ≤ _ := by nlinarith
        have hxS : ∀ y, x ≤ y → S < y := fun y hy => (hS' y (hx.trans hy)).2.2.1
        have u1 := ge_of_deriv_nonpos_of_tendsto (s₁ := x)
          (fun y hy => (hWd y (hxS y hy)).fun_add (hBd y (hxS y hy)))
          (fun y hy => by have := (abs_le.1 (hcmp y (hx.trans hy))).2; linarith)
          (hWlim.add hBlim)
        have u2 := ge_of_deriv_nonpos_of_tendsto (s₁ := x)
          (fun y hy => (hBd y (hxS y hy)).fun_sub (hWd y (hxS y hy)))
          (fun y hy => by have := (abs_le.1 (hcmp y (hx.trans hy))).1; linarith)
          (hBlim.sub hWlim)
        simp only [add_zero, sub_zero] at u1 u2
        rw [abs_le]; constructor <;> linarith
      have h1 := abs_le_exp_of_abs_deriv_le (s₁ := s) (C := 4 * C ^ 2 * m)
        (fun x hx => hrd x (hS' x (hs.trans hx)).2.2.1) (fun x hx => ?_) hrlim
      · refine h1.trans ?_
        have := (hS' s hs).1
        calc 4 * C ^ 2 * m * Real.exp (-s) = 4 * C ^ 2 * Real.exp (-s) * m := by ring
          _ ≤ 1 / 2 * m := by gcongr
          _ = m / 2 := by ring
      · have h2 := pos1 x (hS' x (hs.trans hx)).2.2.1
        rw [abs_div, abs_of_pos (by positivity : 0 < q₁ x ^ 2), div_le_iff₀ (by positivity)]
        refine (hWb x (hs.trans hx)).trans (le_of_eq ?_)
        ring
  filter_upwards [eventually_gt_atTop S'] with s hs
  have hsS := (hS' s hs.le).2.2.1
  have h1 := pos1 s hsS
  have hq : ∀ x, S' ≤ x → q₂ x = q₁ x := by
    intro x hx
    have h2 := hzero x hx
    have h3 := pos1 x (hS' x hx).2.2.1
    simp only [hrdef] at h2
    rw [sub_eq_zero, div_eq_one_iff_eq h3.ne'] at h2
    exact h2
  refine ⟨hq s hs.le, ?_⟩
  have h4 : q₂ =ᶠ[𝓝 s] q₁ := by
    filter_upwards [lt_mem_nhds hs] with x hx using hq x hx.le
  exact ((h2q s hsS).congr_of_eventuallyEq h4.symm).unique (h1q s hsS)

/-- The function `-(2/3) s √s - (1/2) log(4π √s)`; for `s > 0` it is the logarithm of
`e^{-(2/3) s^{3/2}} / (2 √π s^{1/4})`, the leading term of the Airy function at `+∞`. -/
def logAiry (s : ℝ) : ℝ := -(2 / 3 * (s * √s)) - 1 / 2 * Real.log (4 * Real.pi * √s)

private lemma exp_neg_logAiry {s : ℝ} (hs : 0 < s) : Real.exp (-logAiry s) = 2 * √Real.pi * s ^
    (1 / 4 : ℝ)
    *
    Real.exp (2 / 3 * s ^ (3 / 2 : ℝ)) := by
  have hr := Real.sqrt_pos.2 hs
  have hπ := Real.pi_pos
  have h1 : s ^ (3 / 2 : ℝ) = s * √s := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have h2 : Real.exp (1 / 2 * Real.log (4 * Real.pi * √s)) = 2 * √Real.pi * s ^ (1 / 4 : ℝ) := by
    have h3 : 1 / 2 * Real.log (4 * Real.pi * √s) = Real.log (√(4 * Real.pi * √s)) := by
      rw [Real.log_sqrt (by positivity)]; ring
    have h4 : √(4 * Real.pi * √s) = 2 * √Real.pi * √(√s) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h5 : √(√s) = s ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]; norm_num
    rw [h3, Real.exp_log (by positivity), h4, h5]
  have h6 : -logAiry s = 1 / 2 * Real.log (4 * Real.pi * √s) + 2 / 3 * (s * √s) := by
    unfold logAiry; ring
  rw [h6, Real.exp_add, h2, h1]

/-- The Hastings–McLeod conditions on `q : ℝ → ℝ`: `q` is differentiable, its derivative has the
derivative `s q(s) + 2 q(s)³` at every `s` (Painlevé II), and `q(s) e^{-logAiry s} → 1` as `s → ∞`,
that is `q(s) · 2 √π s^{1/4} e^{(2/3) s^{3/2}} → 1`. -/
structure HastingsMcLeod (q : ℝ → ℝ) : Prop where
  dq : ∀ s, HasDerivAt q (deriv q s) s
  dp : ∀ s, HasDerivAt (deriv q) (s * q s + 2 * q s ^ 3) s
  asy : Tendsto (fun s => q s * Real.exp (-logAiry s)) atTop (𝓝 1)

/-- Let `q : ℝ → ℝ` be twice continuously differentiable with `q''(s) = s q(s) + 2 q(s)³` for every
`s` (Painlevé II), and suppose that `q(s) · 2 √π s^{1/4} e^{(2/3) s^{3/2}} → 1` as `s → ∞`. Then `q`
satisfies the Hastings–McLeod conditions. -/
lemma HastingsMcLeod.of {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q)
    (hq_ode : ∀ s, deriv (deriv q) s = s * q s + 2 * q s ^ 3)
    (hq_airy : Tendsto (fun s => q s * (2 * Real.sqrt Real.pi * s ^ (1 / 4 : ℝ) *
      Real.exp (2 / 3 * s ^ (3 / 2 : ℝ)))) atTop (𝓝 1)) : HastingsMcLeod q := by
  have h1 : ContDiff ℝ 1 (deriv q) := by
    have : ContDiff ℝ (1 + 1) q := by norm_num; exact hq
    exact ((contDiff_succ_iff_deriv).1 this).2.2
  refine ⟨fun s => (hq.differentiable (by norm_num) s).hasDerivAt, fun s => ?_, ?_⟩
  · rw [← hq_ode]; exact (h1.differentiable (by norm_num) s).hasDerivAt
  · refine hq_airy.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [exp_neg_logAiry hs]

private lemma logAiry_le {s : ℝ} (hs : 4 ≤ s) : logAiry s ≤ -s := by
  have h1 : 2 ≤ √s := by
    rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hs
  have h2 : 0 ≤ Real.log (4 * Real.pi * √s) := by
    refine Real.log_nonneg ?_
    have := Real.pi_gt_three
    nlinarith
  unfold logAiry; nlinarith

section HMfun

variable {q : ℝ → ℝ} (H : HastingsMcLeod q)
include H

private lemma HastingsMcLeod.continuous : Continuous q := continuous_iff_continuousAt.2 fun s =>
    (H.dq s).continuousAt

/-- If `q` satisfies the Hastings–McLeod conditions, then `q(s) > 0` for all large `s`. -/
lemma HastingsMcLeod.eventually_pos : ∀ᶠ s in atTop, 0 < q s := by
  filter_upwards [H.asy.eventually (lt_mem_nhds zero_lt_one)] with s hs
  exact pos_of_mul_pos_left hs (Real.exp_pos _).le

/-- If `q` satisfies the Hastings–McLeod conditions, then `q(s) ≤ 2 e^{-s}` for all large `s`. -/
lemma HastingsMcLeod.eventually_le : ∀ᶠ s in atTop, q s ≤ 2 * Real.exp (-s) := by
  filter_upwards [H.asy.eventually (gt_mem_nhds one_lt_two), eventually_ge_atTop 4] with s hs hs4
  have h1 : q s = q s * Real.exp (-logAiry s) * Real.exp (logAiry s) := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [h1]
  have h2 : Real.exp (logAiry s) ≤ Real.exp (-s) := Real.exp_le_exp.2 (logAiry_le hs4)
  calc _ ≤ 2 * Real.exp (logAiry s) := by gcongr
    _ ≤ _ := by gcongr

/-- If `q` satisfies the Hastings–McLeod conditions, then `q'` is nonpositive and bounded on a
neighbourhood of `+∞`. -/
lemma HastingsMcLeod.eventually_deriv : ∃ M, ∀ᶠ s in atTop, deriv q s ≤ 0 ∧ |deriv q s| ≤ M := by
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((H.eventually_pos).and
    ((H.eventually_le).and (eventually_ge_atTop 0)))
  have hmono : MonotoneOn (deriv q) (Ici S) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (H.dp x).continuousAt.continuousWithinAt)
      (fun x _ => (H.dp x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    obtain ⟨h1, -, h3⟩ := hS x (le_of_lt hx)
    rw [(H.dp x).deriv]; positivity
  have hneg : ∀ s, S ≤ s → deriv q s ≤ 0 := by
    intro s hs
    by_contra hcon
    push Not at hcon
    have h1 : MonotoneOn q (Ici s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun x _ => (H.dq x).continuousAt.continuousWithinAt)
        (fun x _ => (H.dq x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      exact hcon.le.trans (hmono hs (hs.trans (le_of_lt hx)) (le_of_lt hx))
    have h2 : Tendsto (fun s => 2 * Real.exp (-s)) atTop (𝓝 0) := tendsto_exp_neg 2
    have h3 : q s ≤ 0 := by
      refine ge_of_tendsto h2 ?_
      filter_upwards [eventually_ge_atTop s] with x hx
      exact (h1 self_mem_Ici hx hx).trans (hS x (hs.trans hx)).2.1
    exact absurd h3 (not_le.2 (hS s hs).1)
  refine ⟨|deriv q S|, ?_⟩
  filter_upwards [eventually_ge_atTop S] with s hs
  refine ⟨hneg s hs, ?_⟩
  rw [abs_of_nonpos (hneg s hs), abs_of_nonpos (hneg S le_rfl)]
  linarith [hmono self_mem_Ici hs hs]

private lemma HastingsMcLeod.isBigO : q =O[atTop] fun s => Real.exp (-1 * s) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [H.eventually_pos, H.eventually_le] with s h1 h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h1, abs_of_pos (Real.exp_pos _), neg_one_mul]
  exact h2

private lemma HastingsMcLeod.integrableOn (a : ℝ) : IntegrableOn q (Ioi a) :=
  integrable_of_isBigO_exp_neg one_pos H.continuous.continuousOn H.isBigO

private lemma HastingsMcLeod.isBigO_mul_sq :
    (fun s => s * q s ^ 2) =O[atTop] fun s => Real.exp (-1 * s) := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [H.eventually_pos, H.eventually_le, eventually_ge_atTop 0] with s h1 h2 h3
  have h4 : s * Real.exp (-s) ≤ 1 := by
    have := Real.add_one_le_exp s
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos s)]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_pos (Real.exp_pos _), neg_one_mul]
  calc s * q s ^ 2 ≤ s * (2 * Real.exp (-s)) ^ 2 := by gcongr
    _ = 4 * (s * Real.exp (-s)) * Real.exp (-s) := by ring
    _ ≤ 4 * 1 * Real.exp (-s) := by gcongr
    _ = _ := by ring

/-- If `q` satisfies the Hastings–McLeod conditions, then the function `s ↦ s q(s)²` is integrable
on `(a, ∞)` for every real `a`. -/
lemma HastingsMcLeod.integrableOn_mul_sq (a : ℝ) : IntegrableOn (fun s => s * q s ^ 2) (Ioi a) :=
  integrable_of_isBigO_exp_neg one_pos
    (continuous_id.mul (H.continuous.pow 2)).continuousOn H.isBigO_mul_sq

/-- If `q` satisfies the Hastings–McLeod conditions, then the function `s ↦ q(s)²` is integrable on
`(a, ∞)` for every real `a`. -/
lemma HastingsMcLeod.integrableOn_sq (a : ℝ) : IntegrableOn (fun s => q s ^ 2) (Ioi a) := by
  refine integrable_of_isBigO_exp_neg one_pos (H.continuous.pow 2).continuousOn ?_
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [H.eventually_pos, H.eventually_le, eventually_ge_atTop 0] with s h1 h2 h3
  have h4 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_pos (Real.exp_pos _), neg_one_mul]
  calc q s ^ 2 ≤ (2 * Real.exp (-s)) ^ 2 := by gcongr
    _ = 4 * Real.exp (-s) * Real.exp (-s) := by ring
    _ ≤ 4 * 1 * Real.exp (-s) := by gcongr
    _ = _ := by ring

/-- If `q` satisfies the Hastings–McLeod conditions, then the function `x ↦ q(x) + (x - s) q(x)²` is
integrable on `(s, ∞)` for every real `s`. -/
lemma HastingsMcLeod.integrableOn_combined (s : ℝ) :
    IntegrableOn (fun x => q x + (x - s) * q x ^ 2) (Ioi s) := by
  have h1 := (H.integrableOn s).add
    ((H.integrableOn_mul_sq s).sub ((H.integrableOn_sq s).const_mul s))
  refine h1.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]; ring

end HMfun

-- Derivative of a tail integral.
private lemma hasDerivAt_integral_Ioi {f : ℝ → ℝ} (hf : Continuous f)
    (hi : ∀ a, IntegrableOn f (Ioi a))
    (s : ℝ) : HasDerivAt (fun s => ∫ x in Ioi s, f x) (-f s) s := by
  have h1 : (fun s => ∫ x in Ioi s, f x)
      = fun s => (∫ x in Ioi (0:ℝ), f x) - ∫ x in (0:ℝ)..s, f x := by
    funext s
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hi 0) (hi s)]
    ring
  rw [h1]
  exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_sub _

/-- The integral `∫ₛ^∞ (q(x) + (x - s) q(x)²) dx`. For a Hastings–McLeod function `q`, the
Tracy–Widom distribution function of order one is `exp(-(1/2) twExponent q s)`. -/
def twExponent (q : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x in Ioi s, (q x + (x - s) * q x ^ 2)

/-- The integral `∫ₛ^∞ q(x)² dx`. -/
def sqTail (q : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x in Ioi s, q x ^ 2

/-- If `q` satisfies the Hastings–McLeod conditions, then the function `sqTail q`, that is
`s ↦ ∫ₛ^∞ q(x)² dx`, has at every real `s` the derivative `-q(s)²`. -/
lemma HastingsMcLeod.hasDerivAt_sqTail {q : ℝ → ℝ} (H : HastingsMcLeod q) (s : ℝ) :
    HasDerivAt (sqTail q) (-(q s ^ 2)) s :=
  hasDerivAt_integral_Ioi (H.continuous.pow 2) H.integrableOn_sq s

/-- If `q` satisfies the Hastings–McLeod conditions, then
`twExponent q s = ∫ₛ^∞ q(x) dx + ∫ₛ^∞ x q(x)² dx - s ∫ₛ^∞ q(x)² dx` for every real `s`. -/
lemma HastingsMcLeod.twExponent_eq {q : ℝ → ℝ} (H : HastingsMcLeod q) (s : ℝ) : twExponent q s
    = (∫ x in Ioi s, q x) + ((∫ x in Ioi s, x * q x ^ 2) - s * sqTail q s) := by
  unfold twExponent sqTail
  have h1 : IntegrableOn (fun x => x * q x ^ 2 - s * q x ^ 2) (Ioi s) :=
    (H.integrableOn_mul_sq s).sub ((H.integrableOn_sq s).const_mul s)
  rw [← integral_const_mul, ← integral_sub (H.integrableOn_mul_sq s)
    ((H.integrableOn_sq s).const_mul s), ← integral_add (H.integrableOn s) h1]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only; ring

/-- If `q` satisfies the Hastings–McLeod conditions, then the function `twExponent q` has at every
real `s` the derivative `-(q(s) + ∫ₛ^∞ q(x)² dx)`. -/
lemma HastingsMcLeod.hasDerivAt_twExponent {q : ℝ → ℝ} (H : HastingsMcLeod q) (s : ℝ) :
    HasDerivAt (twExponent q) (-(q s + sqTail q s)) s := by
  have h1 := (hasDerivAt_integral_Ioi H.continuous H.integrableOn s).fun_add
    ((hasDerivAt_integral_Ioi (f := fun s => s * q s ^ 2) (by have := H.continuous; fun_prop)
      H.integrableOn_mul_sq s).fun_sub ((hasDerivAt_id s).fun_mul (H.hasDerivAt_sqTail s)))
  have h2 : twExponent q = fun s => (∫ x in Ioi s, q x) + ((∫ x in Ioi s, x * q x ^ 2)
      - id s * sqTail q s) := funext fun s => H.twExponent_eq s
  rw [h2]
  refine h1.congr_deriv ?_
  simp only [id]; ring

/-- For every function `q : ℝ → ℝ`, `sqTail q s → 0` as `s → +∞`, where the integral `∫ₛ^∞ q(x)² dx`
counts as `0` when `q²` is not integrable on `(s, ∞)`. -/
lemma tendsto_sqTail (q : ℝ → ℝ) : Tendsto (sqTail q) atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero tendsto_id

end

end MathlibExt.Probability.TracyWidom
