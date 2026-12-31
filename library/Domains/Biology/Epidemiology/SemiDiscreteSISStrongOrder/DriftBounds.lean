/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.Envelope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The drift of the log-odds: derivatives, Taylor remainder and slopes

Let the parameters satisfy `Params`. For `U ≥ 0`, the drift
`g(y) = η - (b + γ) e^y + σ²K² e^y / (1 + e^y) - σ²K² / 2` of the log-odds and its first two
derivatives are bounded by `c e^U` on `y ≤ U`, with `c = driftBd` (`abs_logDrift_le`,
`abs_logDriftD1_le`, `abs_logDriftD2_le`). Hence the Taylor remainder is at most
`c e^U (y - x)²` (`drift_taylor`), and all difference quotients on `y ≤ U` lie between
`-(b + γ) e^U` and `σ²K²` (`drift_slope`).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

variable {K β b γ σ I₀ : ℝ}

/-- The first derivative of `logDrift`. -/
noncomputable def logDriftD1 (K b γ σ y : ℝ) : ℝ :=
  -((b + γ) * Real.exp y) + σ ^ 2 * K ^ 2 * (Real.sigmoid y * (1 - Real.sigmoid y))

/-- The second derivative of `logDrift`. -/
private noncomputable def logDriftD2 (K b γ σ y : ℝ) : ℝ :=
  -((b + γ) * Real.exp y) +
    σ ^ 2 * K ^ 2 * (Real.sigmoid y * (1 - Real.sigmoid y) * (1 - 2 * Real.sigmoid y))

private theorem hasDerivAt_logDrift (y : ℝ) :
    HasDerivAt (logDrift K β b γ σ) (logDriftD1 K b γ σ y) y := by
  have he : logDrift K β b γ σ = fun y ↦ sisEta β b γ - (b + γ) * Real.exp y +
      σ ^ 2 * K ^ 2 * Real.sigmoid y - σ ^ 2 * K ^ 2 / 2 :=
    funext logDrift_eq
  rw [he]
  exact ((((Real.hasDerivAt_exp y).const_mul (b + γ)).const_sub (sisEta β b γ)).add
    ((Real.hasDerivAt_sigmoid y).const_mul (σ ^ 2 * K ^ 2))).sub_const _

private theorem hasDerivAt_logDriftD1 (y : ℝ) :
    HasDerivAt (logDriftD1 K b γ σ) (logDriftD2 K b γ σ y) y := by
  have h := Real.hasDerivAt_sigmoid y
  have h3 : HasDerivAt (fun y ↦ Real.sigmoid y * (1 - Real.sigmoid y))
      (Real.sigmoid y * (1 - Real.sigmoid y) * (1 - 2 * Real.sigmoid y)) y :=
    (h.mul (h.const_sub 1)).congr_deriv (by ring)
  exact ((Real.hasDerivAt_exp y).const_mul (b + γ)).neg.add (h3.const_mul (σ ^ 2 * K ^ 2))

theorem continuous_logDriftD1 (K b γ σ : ℝ) : Continuous (logDriftD1 K b γ σ) :=
  continuous_iff_continuousAt.2 fun y ↦ (hasDerivAt_logDriftD1 y).continuousAt

theorem one_le_driftBd (hp : Params K β b γ σ I₀) : 1 ≤ driftBd K β b γ σ := by
  have h1 := hp.γ_pos
  have h2 := hp.b_nonneg
  have h3 := abs_nonneg (sisEta β b γ)
  have h4 : 0 ≤ σ ^ 2 * K ^ 2 := by positivity
  unfold driftBd
  linarith

/-- Under `Params`, if `|a| ≤ |η|`, `|s| ≤ 1`, `y ≤ U` and `0 ≤ U`, then
`|a - (b + γ) e^y + σ²K² s| ≤ c e^U`, with `c = driftBd`. -/
private theorem drift_bound_aux (hp : Params K β b γ σ I₀) {y U a s : ℝ} (hy : y ≤ U) (hU : 0 ≤ U)
    (ha : |a| ≤ |sisEta β b γ|) (hs : |s| ≤ 1) :
    |a - (b + γ) * Real.exp y + σ ^ 2 * K ^ 2 * s| ≤ driftBd K β b γ σ * Real.exp U := by
  have h1 := hp.γ_pos
  have h2 := hp.b_nonneg
  have h3 := abs_nonneg (sisEta β b γ)
  have h4 : 0 ≤ σ ^ 2 * K ^ 2 := by positivity
  have h5 : 1 ≤ Real.exp U := Real.one_le_exp hU
  have h6 : Real.exp y ≤ Real.exp U := Real.exp_le_exp.2 hy
  have h7 := Real.exp_pos y
  have h8 : |(b + γ) * Real.exp y| ≤ (b + γ) * Real.exp U := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h6 (by linarith)
  have h9 : |σ ^ 2 * K ^ 2 * s| ≤ σ ^ 2 * K ^ 2 := by
    rw [abs_mul, abs_of_nonneg h4]
    exact mul_le_of_le_one_right h4 hs
  calc _ ≤ |a| + |(b + γ) * Real.exp y| + |σ ^ 2 * K ^ 2 * s| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ |sisEta β b γ| + (b + γ) * Real.exp U + σ ^ 2 * K ^ 2 := by linarith
    _ ≤ driftBd K β b γ σ * Real.exp U := by
        unfold driftBd
        nlinarith

theorem abs_logDrift_le (hp : Params K β b γ σ I₀) {y U : ℝ} (hy : y ≤ U) (hU : 0 ≤ U) :
    |logDrift K β b γ σ y| ≤ driftBd K β b γ σ * Real.exp U := by
  have h := drift_bound_aux hp (a := sisEta β b γ)
    (s := Real.sigmoid y - 1 / 2) hy hU le_rfl (by
      have h1 := Real.sigmoid_nonneg y
      have h2 := Real.sigmoid_le_one y
      exact abs_le.2 ⟨by linarith, by linarith⟩)
  rw [logDrift_eq]
  convert h using 2
  ring

theorem abs_logDriftD1_le (hp : Params K β b γ σ I₀) {y U : ℝ} (hy : y ≤ U) (hU : 0 ≤ U) :
    |logDriftD1 K b γ σ y| ≤ driftBd K β b γ σ * Real.exp U := by
  have h := drift_bound_aux hp (a := 0) (s := Real.sigmoid y * (1 - Real.sigmoid y)) hy hU
    (by simp) (by
      have h1 := Real.sigmoid_nonneg y
      have h2 := Real.sigmoid_le_one y
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  rw [logDriftD1]
  convert h using 2
  ring

private theorem abs_logDriftD2_le (hp : Params K β b γ σ I₀) {y U : ℝ} (hy : y ≤ U) (hU : 0 ≤ U) :
    |logDriftD2 K b γ σ y| ≤ driftBd K β b γ σ * Real.exp U := by
  have h := drift_bound_aux hp (a := 0)
    (s := Real.sigmoid y * (1 - Real.sigmoid y) * (1 - 2 * Real.sigmoid y)) hy hU (by simp) (by
      have h1 := Real.sigmoid_nonneg y
      have h2 := Real.sigmoid_le_one y
      have h3 : 0 ≤ Real.sigmoid y * (1 - Real.sigmoid y) := mul_nonneg h1 (by linarith)
      have h4 : Real.sigmoid y * (1 - Real.sigmoid y) ≤ 1 := by nlinarith
      have h5 : |1 - 2 * Real.sigmoid y| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_nonneg h3]
      exact (mul_le_mul h4 h5 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  rw [logDriftD2]
  convert h using 2
  ring

/-- The first-order Taylor remainder of a function whose second derivative is at most `C` in
absolute value between `x` and `y`. -/
private theorem taylor_one_bound {f f1 f2 : ℝ → ℝ} {x y C : ℝ} (hf : ∀ z, HasDerivAt f (f1 z) z)
    (hf1 : ∀ z, HasDerivAt f1 (f2 z) z) (hC : ∀ z ∈ Set.uIcc x y, |f2 z| ≤ C) :
    |f y - f x - f1 x * (y - x)| ≤ C * (y - x) ^ 2 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x Set.left_mem_uIcc)
  have hconv : Convex ℝ (Set.uIcc x y) := convex_uIcc x y
  have hb1 : ∀ z ∈ Set.uIcc x y, ‖f1 z - f1 x‖ ≤ C * |y - x| := by
    intro z hz
    have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ ↦ (hf1 w).hasDerivWithinAt)
      (fun w hw ↦ by simpa only [Real.norm_eq_abs] using hC w hw) Set.left_mem_uIcc hz
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [Real.norm_eq_abs]
    exact Set.abs_sub_left_of_mem_uIcc hz
  have hg (z : ℝ) : HasDerivAt (fun z ↦ f z - f1 x * z) (f1 z - f1 x) z :=
    ((hf z).sub ((hasDerivAt_id' z).const_mul (f1 x))).congr_deriv (by ring)
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ ↦ (hg w).hasDerivWithinAt) hb1 Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  calc |f y - f x - f1 x * (y - x)| = |f y - f1 x * y - (f x - f1 x * x)| := by
        congr 1
        ring
    _ ≤ C * |y - x| * |y - x| := h
    _ = C * (y - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- **The Taylor remainder of the drift.** Under `Params`, for `x, y ≤ U` and `U ≥ 0`,
`|g(y) - g(x) - g'(x) (y - x)| ≤ c e^U (y - x)²`, with `g = logDrift` and `c = driftBd`. -/
theorem drift_taylor (hp : Params K β b γ σ I₀) {x y U : ℝ} (hx : x ≤ U) (hy : y ≤ U)
    (hU : 0 ≤ U) :
    |logDrift K β b γ σ y - logDrift K β b γ σ x - logDriftD1 K b γ σ x * (y - x)| ≤
      driftBd K β b γ σ * Real.exp U * (y - x) ^ 2 :=
  taylor_one_bound hasDerivAt_logDrift hasDerivAt_logDriftD1 fun _ hz ↦
    abs_logDriftD2_le hp (hz.2.trans (max_le hx hy)) hU

private theorem logDriftD1_mem (hp : Params K β b γ σ I₀) {y U : ℝ} (hy : y ≤ U) :
    -((b + γ) * Real.exp U) ≤ logDriftD1 K b γ σ y ∧ logDriftD1 K b γ σ y ≤ σ ^ 2 * K ^ 2 := by
  have h1 := hp.γ_pos
  have h2 := hp.b_nonneg
  have h4 : 0 ≤ σ ^ 2 * K ^ 2 := by positivity
  have h6 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hy) (by linarith : 0 ≤ b + γ)
  have h3 := Real.sigmoid_nonneg y
  have h5 := Real.sigmoid_le_one y
  have h7 : 0 ≤ Real.sigmoid y * (1 - Real.sigmoid y) := mul_nonneg h3 (by linarith)
  have h8 : Real.sigmoid y * (1 - Real.sigmoid y) ≤ 1 := by nlinarith
  have h9 := mul_nonneg h4 h7
  have h10 := mul_le_mul_of_nonneg_left h8 h4
  have h11 : 0 ≤ (b + γ) * Real.exp y := by positivity
  unfold logDriftD1
  constructor <;> linarith

/-- **Difference quotients of the drift.** Under `Params`, for `x, y ≤ U` there is `m` between
`-(b + γ) e^U` and `σ²K²` with `g(y) - g(x) = m (y - x)`, where `g = logDrift`. -/
theorem drift_slope (hp : Params K β b γ σ I₀) {x y U : ℝ} (hx : x ≤ U) (hy : y ≤ U) :
    ∃ m, -((b + γ) * Real.exp U) ≤ m ∧ m ≤ σ ^ 2 * K ^ 2 ∧
      logDrift K β b γ σ y - logDrift K β b γ σ x = m * (y - x) := by
  have hc : Continuous (logDrift K β b γ σ) := continuous_logDrift K β b γ σ
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope (logDrift K β b γ σ) (logDriftD1 K b γ σ) h
      hc.continuousOn fun z _ ↦ hasDerivAt_logDrift z
    obtain ⟨h1, h2⟩ := logDriftD1_mem hp (hz.2.le.trans hy)
    refine ⟨_, h1, h2, ?_⟩
    rw [he, div_mul_cancel₀ _ (sub_pos.2 h).ne']
  · obtain ⟨h1, h2⟩ := logDriftD1_mem hp hx
    exact ⟨_, h1, h2, by rw [h]; ring⟩
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope (logDrift K β b γ σ) (logDriftD1 K b γ σ) h
      hc.continuousOn fun z _ ↦ hasDerivAt_logDrift z
    obtain ⟨h1, h2⟩ := logDriftD1_mem hp (hz.2.le.trans hx)
    refine ⟨_, h1, h2, ?_⟩
    have h3 : x - y ≠ 0 := (sub_pos.2 h).ne'
    rw [he]
    field_simp
    ring

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal
