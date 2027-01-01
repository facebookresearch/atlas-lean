/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomMatrix.TracyWidom.EdgeSystem

import Mathlib.Tactic

/-!
# Uniform estimates for the scaled edge system

Estimates near `+∞`, uniform in the small parameters, for the solutions of the scaled edge system.

## Main results

* `EdgeSolution.log_ge`, `EdgeSolution.bounds` : comparison of `q` with the explicit comparison
  function, and exponential decay of `q` and `u`.
* `EdgeSolution.abs_p_le`, `EdgeSolution.abs_K_sub_le`, `EdgeSolution.F_ge` : estimates of the
  other functions.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MathlibExt.Probability.TracyWidom

noncomputable section

-- An increasing function lies below its limit.
private lemma le_of_deriv_nonneg_of_tendsto {f f' : ℝ → ℝ} {s₁ L : ℝ}
    (hf : ∀ s, s₁ ≤ s → HasDerivAt f (f' s) s) (h0 : ∀ s, s₁ ≤ s → 0 ≤ f' s)
    (hlim : Tendsto f atTop (𝓝 L)) : f s₁ ≤ L := by
  have hmono : MonotoneOn f (Ici s₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Ici] at hx
      exact (hf x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      rw [(hf x (le_of_lt hx)).deriv]; exact h0 x (le_of_lt hx)
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop s₁] with x hx
  exact hmono self_mem_Ici hx hx

/-- If `f` has the derivative `f'(s) ≤ 0` for `s ≥ s₁` and `f → L` at `+∞`, then `f(s₁) ≥ L`. -/
lemma ge_of_deriv_nonpos_of_tendsto {f f' : ℝ → ℝ} {s₁ L : ℝ}
    (hf : ∀ s, s₁ ≤ s → HasDerivAt f (f' s) s) (h0 : ∀ s, s₁ ≤ s → f' s ≤ 0)
    (hlim : Tendsto f atTop (𝓝 L)) : L ≤ f s₁ := by
  have h1 := le_of_deriv_nonneg_of_tendsto (f := fun s => -f s) (f' := fun s => -f' s)
    (fun s hs => (hf s hs).neg) (fun s hs => by linarith [h0 s hs]) hlim.neg
  linarith

private lemma hasDerivAt_exp_neg (C s : ℝ) :
    HasDerivAt (fun s => C * Real.exp (-s)) (-(C * Real.exp (-s))) s := by
  have := ((hasDerivAt_neg s).exp).const_mul C
  refine this.congr_deriv ?_; ring

/-- For every real `C`, `C e^{-s} → 0` as `s → +∞`. -/
lemma tendsto_exp_neg (C : ℝ) : Tendsto (fun s => C * Real.exp (-s)) atTop (𝓝 0) := by
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C

/-- If `f` has the derivative `f'(s) ≥ -C e^{-s}` for `s ≥ s₁` and `f → L` at `+∞`, then
`f(s₁) ≤ L + C e^{-s₁}`. -/
lemma le_add_exp_of_deriv_ge {f f' : ℝ → ℝ} {s₁ L C : ℝ}
    (hf : ∀ s, s₁ ≤ s → HasDerivAt f (f' s) s) (h0 : ∀ s, s₁ ≤ s → -(C * Real.exp (-s)) ≤ f' s)
    (hlim : Tendsto f atTop (𝓝 L)) : f s₁ ≤ L + C * Real.exp (-s₁) := by
  have h1 := le_of_deriv_nonneg_of_tendsto (f := fun s => f s - C * Real.exp (-s))
    (fun s hs => (hf s hs).fun_sub (hasDerivAt_exp_neg C s)) (fun s hs => by linarith [h0 s hs])
    (hlim.sub (tendsto_exp_neg C))
  linarith

/-- If `f` has the derivative `f'(s) ≤ C e^{-s}` for `s ≥ s₁` and `f → L` at `+∞`, then
`f(s₁) ≥ L - C e^{-s₁}`. -/
lemma ge_sub_exp_of_deriv_le {f f' : ℝ → ℝ} {s₁ L C : ℝ}
    (hf : ∀ s, s₁ ≤ s → HasDerivAt f (f' s) s) (h0 : ∀ s, s₁ ≤ s → f' s ≤ C * Real.exp (-s))
    (hlim : Tendsto f atTop (𝓝 L)) : L - C * Real.exp (-s₁) ≤ f s₁ := by
  have h1 := le_add_exp_of_deriv_ge (f := fun s => -f s) (f' := fun s => -f' s) (C := C)
    (fun s hs => (hf s hs).neg) (fun s hs => by linarith [h0 s hs]) hlim.neg
  linarith

-- Comparison from infinity for a linear differential inequality.
private lemma nonneg_of_linear_ineq {f f' a : ℝ → ℝ} {c s₁ : ℝ} (hc : c < s₁)
    (ha : ContinuousOn a (Ioi c)) (hf : ∀ s, c < s → HasDerivAt f (f' s) s)
    (hle : ∀ s, s₁ ≤ s → f' s ≤ a s * f s) (hpos : ∀ᶠ s in atTop, 0 ≤ a s)
    (hlim : Tendsto f atTop (𝓝 0)) : 0 ≤ f s₁ := by
  by_contra hcon
  push Not at hcon
  set A : ℝ → ℝ := fun s => ∫ x in s₁..s, a x with hA
  have hAd : ∀ s, c < s → HasDerivAt A (a s) s := by
    intro s hs
    have h1 : IntervalIntegrable a volume s₁ s := by
      refine ContinuousOn.intervalIntegrable (ha.mono fun x hx => ?_)
      have := hx.1
      exact lt_of_lt_of_le (lt_min hc hs) this
    exact intervalIntegral.integral_hasDerivAt_right h1
      (ha.stronglyMeasurableAtFilter isOpen_Ioi s hs) (ha.continuousAt (Ioi_mem_nhds hs))
  have hgd : ∀ s, c < s → HasDerivAt (fun s => f s * Real.exp (-A s))
      ((f' s - a s * f s) * Real.exp (-A s)) s := by
    intro s hs
    refine ((hf s hs).fun_mul ((hAd s hs).neg.exp)).congr_deriv ?_
    simp only [Pi.neg_apply]; ring
  have hanti : AntitoneOn (fun s => f s * Real.exp (-A s)) (Ici s₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x hx =>
      (hgd x (hc.trans_le hx)).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Ici] at hx
      exact (hgd x (hc.trans hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      rw [(hgd x (hc.trans hx)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hle x (le_of_lt hx)]) (Real.exp_pos _).le
  obtain ⟨s₂, hs₂⟩ := eventually_atTop.1 hpos
  set T := max s₁ s₂ with hT
  have hAT : ∀ s, T ≤ s → A T ≤ A s := by
    intro s hs
    have hmono : MonotoneOn A (Ici T) := by
      have hTc : c < T := hc.trans_le (le_max_left _ _)
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x hx =>
        (hAd x (hTc.trans_le hx)).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
      · rw [interior_Ici] at hx
        exact (hAd x (hTc.trans hx)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hx
        rw [(hAd x (hTc.trans hx)).deriv]
        exact hs₂ x ((le_max_right _ _).trans (le_of_lt hx))
    exact hmono self_mem_Ici hs hs
  have hub : ∀ s, T ≤ s → f s ≤ f s₁ * Real.exp (A T) := by
    intro s hs
    have h1 : f s * Real.exp (-A s) ≤ f s₁ * Real.exp (-A s₁) :=
      hanti self_mem_Ici ((le_max_left _ _).trans hs) ((le_max_left _ _).trans hs)
    have h2 : A s₁ = 0 := by simp [hA]
    rw [h2, neg_zero, Real.exp_zero, mul_one] at h1
    have h3 : f s ≤ f s₁ * Real.exp (A s) := by
      have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (A s)).le
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h4
    refine h3.trans (mul_le_mul_of_nonpos_left (Real.exp_le_exp.2 (hAT s hs)) hcon.le)
  have h5 : (0:ℝ) ≤ f s₁ * Real.exp (A T) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop T] with s hs using hub s hs
  exact absurd h5 (not_le.2 (mul_neg_of_neg_of_pos hcon (Real.exp_pos _)))

section Bounds

variable {ε δ : ℝ}

private lemma discRoot_sq_ge (hδε : 4 * δ ≤ ε ^ 2) {s : ℝ} (hs : 0 ≤ s) :
    s * (1 + δ * s) ≤ discRoot ε s ^ 2 := by
  rw [discRoot_sq hs]; nlinarith [mul_nonneg hs hs]

private lemma one_add_le_discRoot (hδ : 0 < δ) (hδ1 : 4 * δ ≤ 1) (hδε : 4 * δ ≤ ε ^ 2) {s : ℝ}
    (hs : 2 ≤ s)
    :
    1 + δ * s ≤ discRoot ε s := by
  refine le_of_sq_le_sq ?_ (discRoot_nonneg ε s)
  refine le_trans ?_ (discRoot_sq_ge hδε (by linarith))
  have h1 : 1 + δ * s ≤ s := by nlinarith
  have h2 : 0 < 1 + δ * s := by positivity
  nlinarith

private lemma half_mul_le_discRoot {s : ℝ} (hs : 0 ≤ s) : ε * s / 2 ≤ discRoot ε s := by
  refine le_of_sq_le_sq ?_ (discRoot_nonneg ε s)
  rw [discRoot_sq hs]; nlinarith

/-- The function `(1 + δ s) y / (4 (s + ε² s² / 4))` of `s`, where `y = smallRoot ε s`. -/
private def riccatiCorr (ε δ s : ℝ) : ℝ :=
  (1 + δ * s) * smallRoot ε s / (4 * (s + ε ^ 2 * s ^ 2 / 4))

private lemma riccatiCorr_eq {s : ℝ} (hs : 0 < s) : riccatiCorr ε δ s = (1 + δ * s) * smallRoot ε s
    /
    (4 * discRoot ε s ^ 2) := by
  rw [discRoot_sq hs.le, riccatiCorr]

private lemma riccatiCorr_nonneg (hε : 0 < ε) (hδ : 0 < δ) {s : ℝ} (hs : 0 < s) :
    0 ≤ riccatiCorr ε δ s := by
  have := smallRoot_pos hε hs.le
  unfold riccatiCorr; positivity

private lemma riccatiCorr_le (hε : 0 < ε) (hδ : 0 < δ) (hδε : 4 * δ ≤ ε ^ 2) {s : ℝ} (hs : 0 < s) :
    riccatiCorr ε δ s ≤ 1 / (4 * s) := by
  have h1 := smallRoot_pos hε hs.le
  have h2 := smallRoot_lt_one hε hs
  have h3 := discRoot_sq_ge hδε hs.le
  have h4 := discRoot_pos (ε := ε) hs
  have h5 : 0 < 1 + δ * s := by positivity
  rw [riccatiCorr_eq hs, div_le_div_iff₀ (by positivity) (by positivity)]
  have h6 : (1 + δ * s) * smallRoot ε s ≤ 1 + δ * s := by nlinarith
  nlinarith

/-- The derivative of `riccatiCorr ε δ` at `s`, for `s > 0`. -/
private def riccatiCorr' (ε δ s : ℝ) : ℝ :=
  riccatiCorr ε δ s * (δ / (1 + δ * s) - ε / (2 * discRoot ε s)
    - (1 + ε ^ 2 * s / 2) / (s + ε ^ 2 * s ^ 2 / 4))

private lemma hasDerivAt_riccatiCorr (_hε : 0 < ε) (hδ : 0 < δ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (riccatiCorr ε δ) (riccatiCorr' ε δ s) s := by
  have h4 := discRoot_pos (ε := ε) hs
  have h5 : 0 < 1 + δ * s := by positivity
  have h1 : HasDerivAt (fun s => 1 + δ * s) δ s := by
    simpa using ((hasDerivAt_id s).const_mul δ).const_add 1
  have h2 : HasDerivAt (fun s : ℝ => 4 * (s + ε ^ 2 * s ^ 2 / 4)) (4 * (1 + ε ^ 2 * s / 2)) s := by
    have := ((hasDerivAt_id s).fun_add
      ((((hasDerivAt_pow 2 s).const_mul (ε ^ 2))).div_const 4)).const_mul 4
    refine this.congr_deriv ?_
    push_cast; ring
  have h3 := (h1.fun_mul (hasDerivAt_smallRoot (ε := ε) hs)).fun_div h2 (by positivity)
  refine h3.congr_deriv ?_
  rw [riccatiCorr', riccatiCorr]
  have h6 : 0 < s + ε ^ 2 * s ^ 2 / 4 := by positivity
  generalize smallRoot ε s = y
  generalize discRoot ε s = w at *
  field_simp
  ring

private lemma riccatiCorr'_nonpos (hε : 0 < ε) (hδ : 0 < δ) {s : ℝ} (hs : 0 < s) :
    riccatiCorr' ε δ s ≤ 0 := by
  have h1 := riccatiCorr_nonneg hε hδ hs
  refine mul_nonpos_of_nonneg_of_nonpos h1 ?_
  have h4 := discRoot_pos (ε := ε) hs
  have h5 : 0 < 1 + δ * s := by positivity
  have h6 : 0 < s + ε ^ 2 * s ^ 2 / 4 := by positivity
  have h7 : δ / (1 + δ * s) ≤ (1 + ε ^ 2 * s / 2) / (s + ε ^ 2 * s ^ 2 / 4) := by
    rw [div_le_div_iff₀ h5 h6]
    have : 0 ≤ ε ^ 2 * s := by positivity
    nlinarith [mul_nonneg hδ.le (mul_nonneg this hs.le), mul_pos hδ hs]
  have h8 : 0 ≤ ε / (2 * discRoot ε s) := by positivity
  linarith

private lemma neg_riccatiCorr'_le (hε : 0 < ε) (hδ : 0 < δ) (hδε : 4 * δ ≤ ε ^ 2) {s : ℝ}
    (hs : 0 < s) :
    -riccatiCorr' ε δ s ≤ 3 / (4 * s ^ 2) := by
  have h1 := riccatiCorr_nonneg hε hδ hs
  have h2 := riccatiCorr_le hε hδ hδε hs
  have h4 := discRoot_pos (ε := ε) hs
  have h5 : 0 < 1 + δ * s := by positivity
  have h6 : 0 < s + ε ^ 2 * s ^ 2 / 4 := by positivity
  have h7 : ε / (2 * discRoot ε s) ≤ 1 / s := by
    rw [div_le_div_iff₀ (by positivity) hs]
    have := half_mul_le_discRoot (ε := ε) hs.le
    linarith
  have h8 : (1 + ε ^ 2 * s / 2) / (s + ε ^ 2 * s ^ 2 / 4) ≤ 2 / s := by
    rw [div_le_div_iff₀ h6 hs]
    have : 0 ≤ ε ^ 2 * s ^ 2 := by positivity
    nlinarith
  have h9 : 0 ≤ δ / (1 + δ * s) := by positivity
  have h10 : -(δ / (1 + δ * s) - ε / (2 * discRoot ε s)
      - (1 + ε ^ 2 * s / 2) / (s + ε ^ 2 * s ^ 2 / 4)) ≤ 3 / s := by
    have : (3:ℝ) / s = 1 / s + 2 / s := by ring
    rw [this]; linarith
  rw [riccatiCorr', ← mul_neg]
  calc riccatiCorr ε δ s * -(δ / (1 + δ * s) - ε / (2 * discRoot ε s)
        - (1 + ε ^ 2 * s / 2) / (s + ε ^ 2 * s ^ 2 / 4))
      ≤ riccatiCorr ε δ s * (3 / s) := mul_le_mul_of_nonneg_left h10 h1
    _ ≤ 1 / (4 * s) * (3 / s) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 3 / (4 * s ^ 2) := by field_simp

private lemma tendsto_riccatiCorr (hε : 0 < ε) (hδ : 0 < δ) (hδε : 4 * δ ≤ ε ^ 2) :
    Tendsto (riccatiCorr ε δ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => 1 / (4 * s)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_gt_atTop 0] with s hs using riccatiCorr_nonneg hε hδ hs
  · filter_upwards [eventually_gt_atTop 0] with s hs using riccatiCorr_le hε hδ hδε hs

private lemma tendsto_discRoot (ε : ℝ) : Tendsto (discRoot ε) atTop atTop := by
  refine tendsto_atTop_mono' _ (f₁ := fun s => √s) ?_ Real.tendsto_sqrt_atTop
  filter_upwards [eventually_ge_atTop 0] with s hs
  refine Real.sqrt_le_sqrt ?_
  have : 0 ≤ ε ^ 2 * s ^ 2 / 4 := by positivity
  linarith

end Bounds

section Riccati

variable {ε δ : ℝ} {q p u K F G : ℝ → ℝ} {Ki : ℝ} (E : EdgeSolution ε δ q p u K F G Ki)

/-- The function `-p / q - √(s + ε² s² / 4) + ε s / 2` of `s`. -/
private def riccatiDev (ε : ℝ) (q p : ℝ → ℝ) (s : ℝ) : ℝ := -(p s / q s) - discRoot ε s + ε * s / 2

include E

/-- If `(q, p, u, K, F, G)` solves the scaled edge system with parameters `ε`, `δ`, then
`1 + δ s > 0` for every `s ≥ 0`. -/
lemma EdgeSolution.dom {s : ℝ} (hs : 0 ≤ s) : 0 < 1 + δ * s := by have := E.hδ; positivity

private lemma EdgeSolution.hasDerivAt_riccatiDev {s : ℝ} (hs : 0 < s) :
    HasDerivAt (riccatiDev ε q p)
    ((riccatiDev ε q p s ^ 2 + 2 * discRoot ε s * riccatiDev ε q p s) / (1 + δ * s) - smallRoot ε s
        / (2 * discRoot ε s)
      - (2 * ((q s + ε * p s) / q s) * q s ^ 2 + δ * u s)) s := by
  have hd := E.dom hs.le
  have hq := E.q_pos s hd
  have hw := discRoot_pos (ε := ε) hs
  have h1 := (((E.dp s hd).fun_div (E.dq s hd) hq.ne').fun_neg.fun_sub
    (hasDerivAt_discRoot (ε := ε) hs)).fun_add (((hasDerivAt_id s).const_mul ε).div_const 2)
  refine h1.congr_deriv ?_
  have h2 := discRoot_sq (ε := ε) hs.le
  unfold riccatiDev smallRoot
  generalize discRoot ε s = w at *
  generalize q s = a at *
  generalize p s = b at *
  generalize u s = c at *
  have h3 : 1 + δ * s ≠ 0 := hd.ne'
  field_simp
  linear_combination (4 * w * a ^ 2 / (1 + δ * s)) * h2

private lemma EdgeSolution.riccatiDev_eq {s : ℝ} (hs : 0 < s) :
    riccatiDev ε q p s = (smallRoot ε s - (q s + ε * p s) / q s) / ε := by
  have hq := E.q_pos s (E.dom hs.le)
  have hε := E.hε
  unfold riccatiDev smallRoot
  field_simp
  ring

private lemma EdgeSolution.tendsto_riccatiDev : Tendsto (riccatiDev ε q p) atTop (𝓝 0) := by
  have h1 := ((tendsto_smallRoot E.hε).sub E.limP).div_const ε
  rw [sub_zero, zero_div] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact (E.riccatiDev_eq hs).symm

private lemma EdgeSolution.continuousOn_riccatiDev : ContinuousOn (riccatiDev ε q p) (Ioi 0) := fun
    _ hs =>
  (E.hasDerivAt_riccatiDev hs).continuousAt.continuousWithinAt

private lemma EdgeSolution.continuousOn_coef {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    ContinuousOn (fun s => (f s + 2 * discRoot ε s) / (1 + δ * s)) (Ioi 0) := by
  have h1 : ContinuousOn (discRoot ε) (Ioi 0) := fun s hs =>
    (hasDerivAt_discRoot (ε := ε) hs).continuousAt.continuousWithinAt
  refine (hf.add (h1.const_smul (2:ℝ))).div (by fun_prop) fun s hs => (E.dom (le_of_lt hs)).ne'

-- The Riccati variable lies above the root of the frozen equation.
private lemma EdgeSolution.riccatiDev_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ riccatiDev ε q p s := by
  have hδ := E.hδ; have hε := E.hε
  refine nonneg_of_linear_ineq (c := 0) hs (E.continuousOn_coef E.continuousOn_riccatiDev)
    (fun x hx => E.hasDerivAt_riccatiDev hx) (fun x hx => ?_) ?_ E.tendsto_riccatiDev
  · have hx0 : 0 < x := hs.trans_le hx
    have hd := E.dom hx0.le
    have h1 := smallRoot_pos hε hx0.le
    have h2 := discRoot_pos (ε := ε) hx0
    have h3 := E.q_pos x hd
    have h4 := E.P_pos x hd
    have h5 := E.u_nonneg x hd
    have h6 : 0 ≤ smallRoot ε x / (2 * discRoot ε x) := by positivity
    have h7 : 0 ≤ 2 * ((q x + ε * p x) / q x) * q x ^ 2 + δ * u x := by positivity
    have h8 : (riccatiDev ε q p x ^ 2 + 2 * discRoot ε x * riccatiDev ε q p x) / (1 + δ * x)
        = (riccatiDev ε q p x + 2 * discRoot ε x) / (1 + δ * x) * riccatiDev ε q p x := by ring
    linarith
  · filter_upwards [E.tendsto_riccatiDev.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)),
      (tendsto_discRoot ε).eventually_ge_atTop 1, eventually_ge_atTop 0] with x h1 h2 hx0
    exact div_nonneg (by linarith) (E.dom hx0).le

/-- If `(q, p, u, K, F, G)` solves the scaled edge system with parameters `ε`, `δ`, then `p(s) ≤ 0`
for every `s > 0`. -/
lemma EdgeSolution.p_nonpos {s : ℝ} (hs : 0 < s) : p s ≤ 0 := by
  have h1 := E.riccatiDev_nonneg hs
  have h2 := half_mul_le_discRoot (ε := ε) hs.le
  have h3 := E.q_pos s (E.dom hs.le)
  unfold riccatiDev at h1
  have h4 : p s / q s ≤ 0 := by linarith
  by_contra hcon
  push Not at hcon
  exact absurd (div_pos hcon h3) (not_lt.2 h4)

-- Lower bound for the deviation.
private lemma EdgeSolution.riccatiDev_ge {s : ℝ} (hδ1 : 4 * δ ≤ 1) (hs : 2 ≤ s) :
    riccatiCorr ε δ s - 1 / s ^ 2 ≤ riccatiDev ε q p s := by
  have hδ := E.hδ; have hε := E.hε
  have hs0 : 0 < s := by linarith
  have hsq : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => 1 / x ^ 2) (-(2 / x ^ 3)) x := by
    intro x hx
    have := (hasDerivAt_pow 2 x).fun_inv (by positivity)
    simp only [one_div]
    refine this.congr_deriv ?_
    push_cast; field_simp
  have hD : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => riccatiDev ε q p x -
      (riccatiCorr ε δ x - 1 / x ^ 2)) _ x :=
    fun x hx => (E.hasDerivAt_riccatiDev hx).fun_sub
        ((hasDerivAt_riccatiCorr hε hδ hx).fun_sub (hsq x hx))
  have hlim : Tendsto (fun x => riccatiDev ε q p x - (riccatiCorr ε δ x - 1 / x ^ 2)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 1 / x ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    simpa using E.tendsto_riccatiDev.sub ((tendsto_riccatiCorr hε hδ E.hδε).sub h1)
  have hcD : ContinuousOn (fun x => riccatiDev ε q p x + (riccatiCorr ε δ x - 1 / x ^ 2)) (Ioi 0) :=
      fun x hx =>
    ((E.hasDerivAt_riccatiDev hx).continuousAt.add ((hasDerivAt_riccatiCorr hε hδ hx).fun_sub
      (hsq x hx)).continuousAt).continuousWithinAt
  have key := nonneg_of_linear_ineq (c := 0) hs0 (E.continuousOn_coef hcD) hD
      (fun x hx => ?_) ?_ hlim
  · linarith
  · have hx2 : 2 ≤ x := hs.trans hx
    have hx0 : 0 < x := by linarith
    have hd := E.dom hx0.le
    have hw := discRoot_pos (ε := ε) hx0
    have hw1 := one_add_le_discRoot hδ hδ1 E.hδε hx2
    have h3 := E.q_pos x hd
    have h4 := E.P_pos x hd
    have h5 := E.u_nonneg x hd
    have h7 : 0 ≤ 2 * ((q x + ε * p x) / q x) * q x ^ 2 + δ * u x := by positivity
    have h8 := neg_riccatiCorr'_le hε hδ E.hδε hx0
    have h9 := riccatiCorr_nonneg hε hδ hx0
    have h10 := riccatiCorr_le hε hδ E.hδε hx0
    have hyD : smallRoot ε x / (2 * discRoot ε x) = 2 * discRoot ε x * riccatiCorr ε δ x /
        (1 + δ * x) := by
      rw [riccatiCorr_eq hx0]; field_simp; ring
    -- the quadratic term
    have h11 : (riccatiCorr ε δ x - 1 / x ^ 2) ^ 2 / (1 + δ * x) ≤ 1 / x ^ 2 := by
      have e1 : (riccatiCorr ε δ x - 1 / x ^ 2) ^ 2 / (1 + δ * x) ≤ (riccatiCorr ε δ x - 1 / x ^ 2)
          ^ 2 :=
        div_le_self (sq_nonneg _) (by nlinarith)
      have e2 : |riccatiCorr ε δ x - 1 / x ^ 2| ≤ 1 / x := by
        have e3 : 1 / (4 * x) = 1 / x / 4 := by field_simp
        have e4 : 1 / x ^ 2 ≤ 1 / x := one_div_le_one_div_of_le hx0 (by nlinarith)
        have e5 : 0 ≤ 1 / x ^ 2 := by positivity
        have e6 : 0 < 1 / x := by positivity
        rw [abs_le]; constructor <;> linarith
      have e7 : (riccatiCorr ε δ x - 1 / x ^ 2) ^ 2 ≤ (1 / x) ^ 2 :=
          sq_le_sq' (by linarith [(abs_le.1 e2).1])
        (abs_le.1 e2).2
      calc _ ≤ _ := e1
        _ ≤ _ := e7
        _ = _ := by field_simp
    have h12 : 2 / x ^ 2 ≤ 2 * discRoot ε x * (1 / x ^ 2) / (1 + δ * x) := by
      rw [div_le_div_iff₀ (by positivity) hd]
      have : 2 * discRoot ε x * (1 / x ^ 2) * x ^ 2 = 2 * discRoot ε x := by field_simp
      rw [this]; linarith
    have h13 : 0 ≤ 2 / x ^ 3 := by positivity
    have h14 : 3 / (4 * x ^ 2) = 3 / 4 * (1 / x ^ 2) := by field_simp
    have h15 : 2 / x ^ 2 = 2 * (1 / x ^ 2) := by ring
    have h16 : (0:ℝ) ≤ 1 / x ^ 2 := by positivity
    have e : (riccatiDev ε q p x + (riccatiCorr ε δ x - 1 / x ^ 2) + 2 * discRoot ε x) / (1 + δ * x)
        * (riccatiDev ε q p x - (riccatiCorr ε δ x - 1 / x ^ 2))
        = (riccatiDev ε q p x ^ 2 + 2 * discRoot ε x * riccatiDev ε q p x) / (1 + δ * x)
          - (riccatiCorr ε δ x - 1 / x ^ 2) ^ 2 / (1 + δ * x) - 2 * discRoot ε x * riccatiCorr ε δ x
              / (1 + δ * x)
          + 2 * discRoot ε x * (1 / x ^ 2) / (1 + δ * x) := by ring
    rw [e, hyD]
    linarith
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have hx0 : 0 < x := by linarith
    have hd := E.dom hx0.le
    refine div_nonneg ?_ hd.le
    have h1 := E.riccatiDev_nonneg hx0
    have h2 := riccatiCorr_nonneg hε hδ hx0
    have h3 := one_add_le_discRoot hδ hδ1 E.hδε hx
    have h4 : 1 / x ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    nlinarith [mul_pos hδ hx0]

-- Upper bound for the deviation, given a bound of the nonlinear terms.
private lemma EdgeSolution.riccatiDev_le {s C : ℝ} (hδ1 : 4 * δ ≤ 1) (hs : 2 ≤ s) (hC : 0 ≤ C)
    (hg : ∀ x, s ≤ x → 2 * ((q x + ε * p x) / q x) * q x ^ 2 + δ * u x ≤ C * Real.exp (-x)) :
    riccatiDev ε q p s ≤ riccatiCorr ε δ s + C * Real.exp (-s) := by
  have hδ := E.hδ; have hε := E.hε
  have hs0 : 0 < s := by linarith
  have hD : ∀ x : ℝ, 0 < x → HasDerivAt
      (fun x => riccatiCorr ε δ x + C * Real.exp (-x) - riccatiDev ε q p x) _ x :=
    fun x hx => ((hasDerivAt_riccatiCorr hε hδ hx).fun_add (hasDerivAt_exp_neg C x)).fun_sub
      (E.hasDerivAt_riccatiDev hx)
  have hlim : Tendsto (fun x => riccatiCorr ε δ x + C * Real.exp (-x) - riccatiDev ε q p x) atTop
      (𝓝 0) := by
    simpa using ((tendsto_riccatiCorr hε hδ E.hδε).add (tendsto_exp_neg C)).sub E.tendsto_riccatiDev
  have hcD : ContinuousOn (fun x => riccatiDev ε q p x + (riccatiCorr ε δ x + C * Real.exp (-x)))
      (Ioi 0) :=
    fun x hx => ((E.hasDerivAt_riccatiDev hx).continuousAt.add
        ((hasDerivAt_riccatiCorr hε hδ hx).fun_add
      (hasDerivAt_exp_neg C x)).continuousAt).continuousWithinAt
  have key := nonneg_of_linear_ineq (c := 0) hs0 (E.continuousOn_coef hcD) hD
      (fun x hx => ?_) ?_ hlim
  · linarith
  · have hx2 : 2 ≤ x := hs.trans hx
    have hx0 : 0 < x := by linarith
    have hd := E.dom hx0.le
    have hw := discRoot_pos (ε := ε) hx0
    have hw1 := one_add_le_discRoot hδ hδ1 E.hδε hx2
    have h8 := riccatiCorr'_nonpos hε hδ hx0
    have h9 := riccatiCorr_nonneg hε hδ hx0
    have h10 : 0 ≤ C * Real.exp (-x) := by positivity
    have hyD : smallRoot ε x / (2 * discRoot ε x) = 2 * discRoot ε x * riccatiCorr ε δ x /
        (1 + δ * x) := by
      rw [riccatiCorr_eq hx0]; field_simp; ring
    have h11 := hg x hx
    have h12 : C * Real.exp (-x) ≤ 2 * discRoot ε x * (C * Real.exp (-x)) / (1 + δ * x) := by
      rw [le_div_iff₀ hd]; nlinarith
    have h13 : 0 ≤ (riccatiCorr ε δ x + C * Real.exp (-x)) ^ 2 / (1 + δ * x) := by positivity
    have e : (riccatiDev ε q p x + (riccatiCorr ε δ x + C * Real.exp (-x)) + 2 * discRoot ε x) /
        (1 + δ * x)
        * (riccatiCorr ε δ x + C * Real.exp (-x) - riccatiDev ε q p x)
        = (riccatiCorr ε δ x + C * Real.exp (-x)) ^ 2 / (1 + δ * x)
            + 2 * discRoot ε x * riccatiCorr ε δ x / (1 + δ * x)
          + 2 * discRoot ε x * (C * Real.exp (-x)) / (1 + δ * x)
          - (riccatiDev ε q p x ^ 2 + 2 * discRoot ε x * riccatiDev ε q p x) / (1 + δ * x) := by
            ring
    rw [e, hyD]
    linarith
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have hx0 : 0 < x := by linarith
    have hd := E.dom hx0.le
    refine div_nonneg ?_ hd.le
    have h1 := E.riccatiDev_nonneg hx0
    have h2 := riccatiCorr_nonneg hε hδ hx0
    have h3 := discRoot_nonneg ε x
    positivity

-- Derivative of the logarithmic deviation from the comparison function.
private lemma EdgeSolution.hasDerivAt_log {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => Real.log (q s) - G s)
      ((riccatiCorr ε δ s - riccatiDev ε q p s) / (1 + δ * s) - ε * q s ^ 2 / 2) s := by
  have hd := E.dom hs.le
  have hq := E.q_pos s hd
  have hw := discRoot_pos (ε := ε) hs
  refine (((E.dq s hd).log hq.ne').fun_sub (E.dG s hs)).congr_deriv ?_
  rw [riccatiCorr_eq hs, riccatiDev]
  generalize 1 + δ * s = T at *
  field_simp
  ring

/-- Let `(q, p, u, K, F, G)` solve the scaled edge system with parameters `ε`, `δ`, and let
`4δ ≤ 1`. Then `log q(s) - G(s) ≥ -1 / s` for `s ≥ 2`. -/
lemma EdgeSolution.log_ge {s : ℝ} (hδ1 : 4 * δ ≤ 1) (hs : 2 ≤ s) :
    -(1 / s) ≤ Real.log (q s) - G s := by
  have hδ := E.hδ; have hε := E.hε
  have hinv : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => 1 / x) (-(1 / x ^ 2)) x := by
    intro x hx
    simpa [one_div] using hasDerivAt_inv hx.ne'
  have h1 := ge_of_deriv_nonpos_of_tendsto (f := fun x => Real.log (q x) - G x + 1 / x) (s₁ := s)
    (L := 0) (fun x hx => (E.hasDerivAt_log (by linarith)).fun_add (hinv x (by linarith)))
    (fun x hx => ?_) (by simpa [one_div] using E.limG.add tendsto_inv_atTop_zero)
  · linarith
  · have hx2 : 2 ≤ x := hs.trans hx
    have hx0 : 0 < x := by linarith
    have hd := E.dom hx0.le
    have h2 := E.riccatiDev_ge hδ1 hx2
    have h3 : (riccatiCorr ε δ x - riccatiDev ε q p x) / (1 + δ * x) ≤ 1 / x ^ 2 := by
      rw [div_le_iff₀ hd]
      have h4 : 0 ≤ 1 / x ^ 2 := by positivity
      have h5 : 0 ≤ δ * x := by positivity
      nlinarith [mul_nonneg h4 h5]
    have h6 : 0 ≤ ε * q x ^ 2 / 2 := by positivity
    linarith

-- Decay of the comparison function.
private lemma EdgeSolution.G_le {s : ℝ} (hδ1 : 4 * δ ≤ 1) (hs : 2 ≤ s) : G s ≤ G 2 - (s - 2) := by
  have hδ := E.hδ; have hε := E.hε
  have hanti : AntitoneOn (fun s => G s + s) (Ici 2) := by
    have hd : ∀ x : ℝ, 2 ≤ x → HasDerivAt (fun s => G s + s) _ x := fun x hx =>
      (E.dG x (by linarith)).fun_add (hasDerivAt_id x)
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x hx =>
      (hd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Ici] at hx
      exact (hd x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      have hx2 : (2:ℝ) ≤ x := le_of_lt hx
      have hx0 : 0 < x := by linarith
      rw [(hd x hx2).deriv]
      have h1 := one_add_le_discRoot hδ hδ1 E.hδε hx2
      have h2 := smallRoot_pos hε hx0.le
      have h3 := E.dom hx0.le
      have h4 : 1 ≤ discRoot ε x / (1 + δ * x) := by rw [le_div_iff₀ h3]; linarith
      have h5 : 0 ≤ smallRoot ε x / (4 * discRoot ε x ^ 2) := by positivity
      have h6 : -discRoot ε x / (1 + δ * x) = -(discRoot ε x / (1 + δ * x)) := by ring
      rw [h6]; linarith
  have := hanti self_mem_Ici hs hs
  simp only at this
  linarith

-- Bounds valid as long as the logarithmic deviation stays below `log 2`.
private lemma EdgeSolution.bounds_of_log_le {s c : ℝ} (hδ1 : 4 * δ ≤ 1) (hε1 : ε ≤ 1) (hs : 2 ≤ s)
    (hG : 2 * Real.exp (G 2 + 2) ≤ c) (hL : ∀ x, s ≤ x → Real.log (q x) - G x ≤ Real.log 2) :
    q s ≤ c * Real.exp (-s) ∧ u s ≤ c ^ 2 * Real.exp (-s) ∧
      Real.log (q s) - G s ≤ 4 * c ^ 2 * Real.exp (-s) := by
  have hδ := E.hδ; have hε := E.hε
  have hq : ∀ x, s ≤ x → q x ≤ c * Real.exp (-x) := by
    intro x hx
    have hx2 : 2 ≤ x := hs.trans hx
    have h1 := E.q_pos x (E.dom (by linarith))
    have h2 := E.G_le hδ1 hx2
    have h3 := hL x hx
    have h4 : Real.log (q x) ≤ Real.log 2 + (G 2 + 2) + -x := by linarith
    rw [Real.log_le_iff_le_exp h1, Real.exp_add, Real.exp_add, Real.exp_log two_pos] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right hG (Real.exp_pos _).le)
  have hq2 : ∀ x, s ≤ x → q x ^ 2 ≤ c ^ 2 * Real.exp (-x) := by
    intro x hx
    have hx2 : 2 ≤ x := hs.trans hx
    have h1 := E.q_pos x (E.dom (by linarith))
    have h2 := hq x hx
    have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc q x ^ 2 ≤ (c * Real.exp (-x)) ^ 2 := by gcongr
      _ = c ^ 2 * (Real.exp (-x) * Real.exp (-x)) := by ring
      _ ≤ c ^ 2 * (Real.exp (-x) * 1) := by gcongr
      _ = _ := by ring
  have hPq : ∀ x, 0 < x → q x + ε * p x ≤ q x := fun x hx => by
    have := E.p_nonpos hx
    nlinarith
  have hu : ∀ x, s ≤ x → u x ≤ c ^ 2 * Real.exp (-x) := by
    intro x hx
    have hx2 : 2 ≤ x := hs.trans hx
    have hx0 : 0 < x := by linarith
    have hd := E.dom hx0.le
    have h1 : (1 + δ * x) * u x ≤ 0 + c ^ 2 * Real.exp (-x) := by
      refine le_add_exp_of_deriv_ge (f := fun x => (1 + δ * x) * u x)
        (f' := fun x => -(q x ^ 2 + ε * p x * q x)) (fun y hy => ?_) (fun y hy => ?_) E.limu
      · have hy0 : 0 < y := hx0.trans_le hy
        have hyd := E.dom hy0.le
        have h2 : HasDerivAt (fun s => 1 + δ * s) δ y := by
          simpa using ((hasDerivAt_id y).const_mul δ).const_add 1
        refine (h2.fun_mul (E.du y hyd)).congr_deriv ?_
        have : 1 + δ * y ≠ 0 := hyd.ne'
        field_simp; ring
      · have hy0 : 0 < y := hx0.trans_le hy
        have h3 := hq2 y (hx.trans hy)
        have h4 := hPq y hy0
        have h5 := E.q_pos y (E.dom hy0.le)
        nlinarith
    have h2 := E.u_nonneg x hd
    nlinarith [mul_nonneg (mul_nonneg hδ.le hx0.le) h2]
  refine ⟨hq s le_rfl, hu s le_rfl, ?_⟩
  have hdd : ∀ x, s ≤ x → riccatiDev ε q p x ≤ riccatiCorr ε δ x + 3 * c ^ 2 * Real.exp (-x) := by
    intro x hx
    refine E.riccatiDev_le hδ1 (hs.trans hx) (by positivity) fun y hy => ?_
    have hy0 : 0 < y := by linarith
    have hyd := E.dom hy0.le
    have h1 := E.q_pos y hyd
    have h2 := hq2 y (hx.trans hy)
    have h3 := hu y (hx.trans hy)
    have h4 := hPq y hy0
    have h5 : (q y + ε * p y) / q y ≤ 1 := by rw [div_le_one h1]; exact h4
    have h6 := E.u_nonneg y hyd
    have h7 : (q y + ε * p y) / q y * q y ^ 2 ≤ 1 * q y ^ 2 := by gcongr
    nlinarith
  have h1 := le_add_exp_of_deriv_ge (s₁ := s) (L := 0) (C := 4 * c ^ 2)
    (fun x hx => E.hasDerivAt_log (by linarith)) (fun x hx => ?_) E.limG
  · linarith
  · have hx2 : 2 ≤ x := hs.trans hx
    have hx0 : 0 < x := by linarith
    have hd := E.dom hx0.le
    have h2 := hdd x hx
    have h3 := hq2 x hx
    have h4 : -(3 * c ^ 2 * Real.exp (-x))
        ≤ (riccatiCorr ε δ x - riccatiDev ε q p x) / (1 + δ * x) := by
      rw [le_div_iff₀ hd]
      have h5 : 0 ≤ 3 * c ^ 2 * Real.exp (-x) := by positivity
      nlinarith [mul_nonneg h5 (mul_nonneg hδ.le hx0.le)]
    have h6 : 0 ≤ q x ^ 2 := sq_nonneg _
    have h7 : ε * q x ^ 2 ≤ 1 * q x ^ 2 := by gcongr
    have h8 : 0 ≤ c ^ 2 * Real.exp (-x) := by positivity
    linarith

/-- **Uniform estimates near `+∞`.** Let `(q, p, u, K, F, G)` solve the scaled edge system with
parameters `ε ≤ 1` and `4δ ≤ 1`, and let `S ≥ 2` and `c` satisfy `2 e^{G(2) + 2} ≤ c` and
`4c² e^{-S} < log 2`. Then `q(s) ≤ c e^{-s}`, `u(s) ≤ c² e^{-s}` and `log q(s) - G(s) ≤ 4c² e^{-s}`
for `s ≥ S`. -/
lemma EdgeSolution.bounds {S c : ℝ} (hδ1 : 4 * δ ≤ 1) (hε1 : ε ≤ 1) (hS : 2 ≤ S)
    (hG : 2 * Real.exp (G 2 + 2) ≤ c) (hSc : 4 * c ^ 2 * Real.exp (-S) < Real.log 2) {s : ℝ}
    (hs : S ≤ s) :
    q s ≤ c * Real.exp (-s) ∧ u s ≤ c ^ 2 * Real.exp (-s) ∧
      Real.log (q s) - G s ≤ 4 * c ^ 2 * Real.exp (-s) := by
  set L : ℝ → ℝ := fun x => Real.log (q x) - G x with hL
  have hLc : ∀ x, S ≤ x → ContinuousAt L x := fun x hx =>
    (E.hasDerivAt_log (by linarith)).continuousAt
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have key : ∀ x, S ≤ x → L x ≤ Real.log 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₀, hx₀, hLx₀⟩ := hcon
    obtain ⟨T, hT⟩ := eventually_atTop.1 (E.limG.eventually (gt_mem_nhds hlog2))
    -- the last point where the bound fails
    have hcl : IsClosed (Icc x₀ (max T x₀) ∩ L ⁻¹' Ici (Real.log 2)) := by
      refine ContinuousOn.preimage_isClosed_of_isClosed (fun x hx => ?_) isClosed_Icc isClosed_Ici
      exact (hLc x (hx₀.trans hx.1)).continuousWithinAt
    obtain ⟨y, ⟨hyI, hyL⟩, hymax⟩ := (isCompact_Icc.of_isClosed_subset hcl
      inter_subset_left).exists_isGreatest ⟨x₀, left_mem_Icc.2 (le_max_right _ _), hLx₀.le⟩
    have hyS : S ≤ y := hx₀.trans hyI.1
    have hafter : ∀ x, y < x → L x < Real.log 2 := by
      intro x hx
      by_contra hc2
      push Not at hc2
      rcases le_or_gt x (max T x₀) with h | h
      · exact absurd (hymax ⟨⟨hyI.1.trans hx.le, h⟩, hc2⟩) (not_le.2 hx)
      · have := hT x ((le_max_left _ _).trans h.le)
        exact absurd this (not_lt.2 hc2)
    have hyle : L y ≤ Real.log 2 := by
      have h1 : Tendsto L (𝓝[>] y) (𝓝 (L y)) := (hLc y hyS).tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto h1 ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using (hafter x hx).le
    have h2 := (E.bounds_of_log_le hδ1 hε1 (hS.trans hyS) hG (fun x hx => by
      rcases hx.eq_or_lt with rfl | h
      · exact hyle
      · exact (hafter x h).le)).2.2
    have h3 : Real.exp (-y) ≤ Real.exp (-S) := Real.exp_le_exp.2 (by linarith)
    have h4 : 4 * c ^ 2 * Real.exp (-y) ≤ 4 * c ^ 2 * Real.exp (-S) := by gcongr
    have h5 : Real.log 2 ≤ L y := hyL
    linarith
  exact E.bounds_of_log_le hδ1 hε1 (hS.trans hs) hG fun x hx => key x (hs.trans hx)

/-- Let `(q, p, u, K, F, G)` solve the scaled edge system with parameters `ε ≤ 1` and `4δ ≤ 1`, and
let `S ≥ 2` and `c` satisfy `2 e^{G(2) + 2} ≤ c` and `4c² e^{-S} < log 2`. Then
`|p(s)| ≤ (2 + 3c²) c` for `s ≥ S`. -/
lemma EdgeSolution.abs_p_le {S c : ℝ} (hδ1 : 4 * δ ≤ 1) (hε1 : ε ≤ 1) (hS : 2 ≤ S)
    (hG : 2 * Real.exp (G 2 + 2) ≤ c) (hSc : 4 * c ^ 2 * Real.exp (-S) < Real.log 2) {s : ℝ}
    (hs : S ≤ s) : |p s| ≤ (2 + 3 * c ^ 2) * c := by
  have hc : 0 ≤ c := (mul_pos two_pos (Real.exp_pos _)).le.trans hG
  have hδ := E.hδ; have hε := E.hε
  have hs2 : 2 ≤ s := hS.trans hs
  have hs0 : 0 < s := by linarith
  have hq0 := E.q_pos s (E.dom hs0.le)
  obtain ⟨h1, h2, h3⟩ := E.bounds hδ1 hε1 hS hG hSc hs
  have hdd : riccatiDev ε q p s ≤ riccatiCorr ε δ s + 3 * c ^ 2 * Real.exp (-s) := by
    refine E.riccatiDev_le hδ1 hs2 (by positivity) fun y hy => ?_
    have hy0 : 0 < y := by linarith
    have hyd := E.dom hy0.le
    obtain ⟨h4, h5, -⟩ := E.bounds hδ1 hε1 hS hG hSc (hs.trans hy)
    have h6 := E.q_pos y hyd
    have h7 := E.p_nonpos hy0
    have h8 : (q y + ε * p y) / q y ≤ 1 := by rw [div_le_one h6]; nlinarith
    have h9 := E.u_nonneg y hyd
    have h10 : (q y + ε * p y) / q y * q y ^ 2 ≤ 1 * q y ^ 2 := by gcongr
    have h11 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h12 : q y ^ 2 ≤ c ^ 2 * Real.exp (-y) := by
      calc q y ^ 2 ≤ (c * Real.exp (-y)) ^ 2 := by gcongr
        _ = c ^ 2 * (Real.exp (-y) * Real.exp (-y)) := by ring
        _ ≤ c ^ 2 * (Real.exp (-y) * 1) := by gcongr
        _ = _ := by ring
    nlinarith
  have h4 := riccatiCorr_le hε hδ E.hδε hs0
  have h5 : 1 / (4 * s) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h6 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  -- the root is at most `√s ≤ s`
  have h7 : discRoot ε s - ε * s / 2 ≤ s := by
    have h8 : discRoot ε s ≤ s + ε * s / 2 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [mul_pos hε hs0]
    linarith
  have h9 : -(p s) = (riccatiDev ε q p s + (discRoot ε s - ε * s / 2)) * q s := by
    unfold riccatiDev; field_simp; ring
  have h10 := E.p_nonpos hs0
  have h11 := E.riccatiDev_nonneg hs0
  have h12 := half_mul_le_discRoot (ε := ε) hs0.le
  rw [abs_of_nonpos h10, h9]
  have h13 : s * Real.exp (-s) ≤ 1 := by
    have := Real.add_one_le_exp s
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos s)]; linarith
  have h14 : riccatiDev ε q p s ≤ 1 + 3 * c ^ 2 := by
    have : 3 * c ^ 2 * Real.exp (-s) ≤ 3 * c ^ 2 * 1 := by gcongr
    linarith
  calc (riccatiDev ε q p s + (discRoot ε s - ε * s / 2)) * q s
      ≤ ((1 + 3 * c ^ 2) + s) * (c * Real.exp (-s)) := by
        refine mul_le_mul (by linarith) h1 hq0.le (by positivity)
    _ = (1 + 3 * c ^ 2) * c * Real.exp (-s) + c * (s * Real.exp (-s)) := by ring
    _ ≤ (1 + 3 * c ^ 2) * c * 1 + c * 1 := by gcongr
    _ = _ := by ring

/-- The number `(5 + 2c) c`. -/
def coeffConst (c : ℝ) : ℝ := (5 + 2 * c) * c

/-- Let `(q, p, u, K, F, G)` solve the scaled edge system with parameters `ε ≤ 1` and `4δ ≤ 1` and
limit `K → Ki` with `|Ki| ≤ 2`. Let `S ≥ 2` and `c` satisfy `2 e^{G(2) + 2} ≤ c`,
`4c² e^{-S} < log 2` and `(5 + 2c) c e^{-S} < 1`. Then `|K(s) - Ki| ≤ (5 + 2c) c e^{-s}` for
`s ≥ S`. -/
lemma EdgeSolution.abs_K_sub_le {S c : ℝ} (hδ1 : 4 * δ ≤ 1) (hε1 : ε ≤ 1) (hS : 2 ≤ S)
    (hG : 2 * Real.exp (G 2 + 2) ≤ c) (hSc : 4 * c ^ 2 * Real.exp (-S) < Real.log 2)
    (hSK : coeffConst c * Real.exp (-S) < 1) (hKi : |Ki| ≤ 2) {s : ℝ} (hs : S ≤ s) :
    |K s - Ki| ≤ coeffConst c * Real.exp (-s) := by
  have hc : 0 ≤ c := (mul_pos two_pos (Real.exp_pos _)).le.trans hG
  have hδ := E.hδ; have hε := E.hε
  have hcK : 0 ≤ coeffConst c := by unfold coeffConst; positivity
  have hKc : ∀ x, S ≤ x → ContinuousAt (fun x => |K x - Ki|) x := fun x hx =>
    ((E.dK x (E.dom (by linarith))).continuousAt.sub continuousAt_const).abs
  -- the derivative bound while `|K| ≤ 3`
  have hder : ∀ x, S ≤ x → |K x - Ki| ≤ 1 → |(q x + ε * p x - q x * K x ^ 2) / (2 * √(1 + δ * x))
      + ε * q x ^ 2 * K x / 2| ≤ coeffConst c * Real.exp (-x) := by
    intro x hx hKx
    have hx0 : 0 < x := by linarith
    have hd := E.dom hx0.le
    obtain ⟨h1, -, -⟩ := E.bounds hδ1 hε1 hS hG hSc hx
    have h2 := E.q_pos x hd
    have h3 := E.P_pos x hd
    have h4 := E.p_nonpos hx0
    have h5 : |K x| ≤ 3 := by
      have : K x = (K x - Ki) + Ki := by ring
      rw [this]; exact (abs_add_le _ _).trans (by linarith)
    have h6 : K x ^ 2 ≤ 9 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (K x)]
    have h7 : 1 ≤ √(1 + δ * x) := by
      rw [Real.one_le_sqrt]; nlinarith
    have h8 : |q x + ε * p x - q x * K x ^ 2| ≤ 10 * q x := by
      have h9 : q x + ε * p x ≤ q x := by nlinarith
      have h10 : q x * K x ^ 2 ≤ q x * 9 := by gcongr
      have h11 : 0 ≤ q x * K x ^ 2 := by positivity
      rw [abs_le]; constructor <;> linarith
    have h12 : |(q x + ε * p x - q x * K x ^ 2) / (2 * √(1 + δ * x))| ≤ 5 * q x := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * √(1 + δ * x)), div_le_iff₀ (by positivity)]
      nlinarith
    have h13 : |ε * q x ^ 2 * K x / 2| ≤ 2 * c * q x := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hε, abs_of_nonneg (sq_nonneg (q x)),
        abs_of_pos (two_pos : (0:ℝ) < 2), div_le_iff₀ two_pos]
      have h14 : q x ≤ c :=
        h1.trans (mul_le_of_le_one_right hc (Real.exp_le_one_iff.2 (by linarith)))
      calc ε * q x ^ 2 * |K x| ≤ 1 * q x ^ 2 * 3 := by gcongr
        _ = 3 * (q x * q x) := by ring
        _ ≤ 3 * (c * q x) := by gcongr
        _ ≤ 2 * c * q x * 2 := by nlinarith [mul_nonneg hc h2.le]
    calc _ ≤ 5 * q x + 2 * c * q x := (abs_add_le _ _).trans (add_le_add h12 h13)
      _ = (5 + 2 * c) * q x := by ring
      _ ≤ (5 + 2 * c) * (c * Real.exp (-x)) := by gcongr
      _ = _ := by unfold coeffConst; ring
  have hest : ∀ y, S ≤ y → (∀ x, y ≤ x → |K x - Ki| ≤ 1) →
      |K y - Ki| ≤ coeffConst c * Real.exp (-y) := by
    intro y hy hall
    have h1 := le_add_exp_of_deriv_ge (s₁ := y) (C := coeffConst c) (fun x hx => E.dK x
      (E.dom (by linarith))) (fun x hx => (abs_le.1 (hder x (hy.trans hx) (hall x hx))).1) E.limK
    have h2 := ge_sub_exp_of_deriv_le (s₁ := y) (C := coeffConst c) (fun x hx => E.dK x
      (E.dom (by linarith))) (fun x hx => (abs_le.1 (hder x (hy.trans hx) (hall x hx))).2) E.limK
    rw [abs_le]; constructor <;> linarith
  have key : ∀ x, S ≤ x → |K x - Ki| ≤ 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₀, hx₀, hLx₀⟩ := hcon
    have hlim : Tendsto (fun x => |K x - Ki|) atTop (𝓝 0) := by
      have := (E.limK.sub_const Ki).abs
      simpa using this
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
    have hcl : IsClosed (Icc x₀ (max T x₀) ∩ (fun x => |K x - Ki|) ⁻¹' Ici 1) := by
      refine ContinuousOn.preimage_isClosed_of_isClosed (fun x hx => ?_) isClosed_Icc isClosed_Ici
      exact (hKc x (hx₀.trans hx.1)).continuousWithinAt
    obtain ⟨y, ⟨hyI, hyL⟩, hymax⟩ := (isCompact_Icc.of_isClosed_subset hcl
      inter_subset_left).exists_isGreatest ⟨x₀, left_mem_Icc.2 (le_max_right _ _), hLx₀.le⟩
    have hyS : S ≤ y := hx₀.trans hyI.1
    have hafter : ∀ x, y < x → |K x - Ki| < 1 := by
      intro x hx
      by_contra hc2
      push Not at hc2
      rcases le_or_gt x (max T x₀) with h | h
      · exact absurd (hymax ⟨⟨hyI.1.trans hx.le, h⟩, hc2⟩) (not_le.2 hx)
      · have := hT x ((le_max_left _ _).trans h.le)
        exact absurd this (not_lt.2 hc2)
    have hyle : |K y - Ki| ≤ 1 := by
      have h1 : Tendsto (fun x => |K x - Ki|) (𝓝[>] y) (𝓝 |K y - Ki|) :=
        (hKc y hyS).tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto h1 ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using (hafter x hx).le
    have h2 := hest y hyS (fun x hx => by
      rcases hx.eq_or_lt with rfl | h
      · exact hyle
      · exact (hafter x h).le)
    have h3 : coeffConst c * Real.exp (-y) ≤ coeffConst c * Real.exp (-S) := by
      have : Real.exp (-y) ≤ Real.exp (-S) := Real.exp_le_exp.2 (by linarith)
      gcongr
    have h5 : 1 ≤ |K y - Ki| := hyL
    linarith
  exact hest s hs fun x hx => key x (hs.trans hx)

/-- Let `(q, p, u, K, F, G)` solve the scaled edge system with parameters `ε ≤ 1` and `4δ ≤ 1` and
limit `K → Ki` with `|Ki| ≤ 2`. Let `S ≥ 2` and `c` satisfy `2 e^{G(2) + 2} ≤ c`,
`4c² e^{-S} < log 2` and `(5 + 2c) c e^{-S} < 1`. Then `F(s) ≥ 1 - (c² + 3c) e^{-s}` for `s ≥ S`. -/
lemma EdgeSolution.F_ge {S c : ℝ} (hδ1 : 4 * δ ≤ 1) (hε1 : ε ≤ 1) (hS : 2 ≤ S)
    (hG : 2 * Real.exp (G 2 + 2) ≤ c) (hSc : 4 * c ^ 2 * Real.exp (-S) < Real.log 2)
    (hSK : coeffConst c * Real.exp (-S) < 1) (hKi : |Ki| ≤ 2) {s : ℝ} (hs : S ≤ s) :
    1 - (c ^ 2 + 3 * c) * Real.exp (-s) ≤ F s := by
  have hc : 0 ≤ c := (mul_pos two_pos (Real.exp_pos _)).le.trans hG
  have hδ := E.hδ
  have hcK : 0 ≤ coeffConst c := by unfold coeffConst; positivity
  refine ge_sub_exp_of_deriv_le (fun x hx => E.dF x (E.dom (by linarith))) (fun x hx => ?_) E.limF
  have hxS := hs.trans hx
  have hx0 : 0 < x := by linarith
  have hd := E.dom hx0.le
  obtain ⟨h1, h2, -⟩ := E.bounds hδ1 hε1 hS hG hSc hxS
  have h3 := E.abs_K_sub_le hδ1 hε1 hS hG hSc hSK hKi hxS
  have h4 := E.q_pos x hd
  have h5 := E.F_nonneg x hd
  have h6 := E.F_le x hd
  have h7 : K x ≤ 3 := by
    have e1 : coeffConst c * Real.exp (-x) ≤ coeffConst c * Real.exp (-S) := by
      have : Real.exp (-x) ≤ Real.exp (-S) := Real.exp_le_exp.2 (by linarith)
      gcongr
    have e2 := (abs_le.1 h3).2
    have e3 := (abs_le.1 hKi).2
    linarith
  have h8 : 1 ≤ √(1 + δ * x) := by rw [Real.one_le_sqrt]; nlinarith
  have h9 : K x * q x / √(1 + δ * x) ≤ 3 * (c * Real.exp (-x)) := by
    rw [div_le_iff₀ (by positivity)]
    have e4 : 0 ≤ 3 * (c * Real.exp (-x)) := by positivity
    calc K x * q x ≤ 3 * (c * Real.exp (-x)) := by nlinarith
      _ = 3 * (c * Real.exp (-x)) * 1 := by ring
      _ ≤ _ := by gcongr
  have h10 : u x + K x * q x / √(1 + δ * x) ≤ (c ^ 2 + 3 * c) * Real.exp (-x) := by linarith
  have h11 : 0 ≤ (c ^ 2 + 3 * c) * Real.exp (-x) := by positivity
  nlinarith

end Riccati

end

end MathlibExt.Probability.TracyWidom
