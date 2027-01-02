/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal.Expansions

/-!
# The modular forms on the imaginary axis

At the points `i t` with `t > 0`, the Eisenstein series `E₂` and the forms `formV`, `formW` take
real values `axE t`, `axV t`, `axW t`, and the last two are positive. These functions of `t` satisfy
a system of differential equations (`hasDerivAt_axE`, `hasDerivAt_axV`, `hasDerivAt_axW`), and
`t ↦ 1 / t` exchanges `axV` and `axW` up to the factor `t²` (`axV_inv`, `axW_inv`).
-/

open UpperHalfPlane hiding I
open Complex Filter ModularForm EisensteinSeries Derivative
open scoped ArithmeticFunction.sigma Manifold Topology Real

namespace MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal

@[expose] public section

-- The point `i t` of the upper half plane for `t > 0`, with a junk value for `t ≤ 0`.
noncomputable def axisPoint (t : ℝ) : ℍ := ofComplex (t * I)

-- The real part of `E₂(i t)`.
noncomputable def axE (t : ℝ) : ℝ := (E2 (axisPoint t)).re

-- The real part of `formV (i t)`.
noncomputable def axV (t : ℝ) : ℝ := (formV (axisPoint t)).re

-- The real part of `formW (i t)`.
noncomputable def axW (t : ℝ) : ℝ := (formW (axisPoint t)).re

-- The polynomial in `axV t` and `axW t` that gives `E₄(i t)`.
noncomputable def axP (t : ℝ) : ℝ := axV t ^ 2 + axV t * axW t + axW t ^ 2

-- The polynomial in `axV t` and `axW t` that gives `E₆(i t)`.
noncomputable def axQ (t : ℝ) : ℝ :=
  (2 * axV t + axW t) * (axV t + 2 * axW t) * (axW t - axV t) / 2

end

public section

variable {t : ℝ}

-- For `t > 0`, the point `axisPoint t` is `i t`.
lemma coe_axisPoint (ht : 0 < t) : (axisPoint t : ℂ) = t * I := by
  rw [axisPoint, ofComplex_apply_of_im_pos (by simpa using ht)]

-- For `t > 0`, the value of `exp(π i τ)` at `τ = i t`.
lemma nome_axisPoint (ht : 0 < t) : nome (axisPoint t) = (rexp (-(π * t)) : ℝ) := by
  rw [nome, coe_axisPoint ht, show (π * I * (t * I) : ℂ) = ((-(π * t) : ℝ) : ℂ) by
    push_cast; linear_combination (π * t : ℂ) * I_sq, ofReal_exp]

private lemma axisPoint_inv (ht : 0 < t) : (axisPoint t⁻¹ : ℂ) = -1 / axisPoint t := by
  have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [coe_axisPoint ht, coe_axisPoint (inv_pos.mpr ht)]
  push_cast
  field_simp
  rw [I_sq]

/-! ### Real values -/

private lemma hasSum_E2_re {τ : ℍ} {x : ℝ} (hx : Function.Periodic.qParam 1 τ = x) :
    E2 τ = (E2 τ).re ∧
      HasSum (fun m : ℕ ↦ (if m = 0 then 1 else -24 * (σ 1 m : ℝ)) * x ^ m) (E2 τ).re := by
  have h := hasSum_E2 hx
  have h1 : HasSum (fun m : ℕ ↦ (((if m = 0 then 1 else -24 * (σ 1 m : ℝ)) * x ^ m : ℝ) : ℂ))
      (E2 τ) := h.congr_fun fun m ↦ by split_ifs <;> push_cast <;> rfl
  have h2 := Complex.hasSum_re h1
  simp only [ofReal_re] at h2
  exact ⟨h1.unique (Complex.hasSum_ofReal.mpr h2), h2⟩

private lemma qParam_halve_axis (ht : 0 < t) :
    Function.Periodic.qParam 1 (halve (axisPoint t)) = (rexp (-(π * t)) : ℝ) := by
  rw [qParam_halve, nome_axisPoint ht]

private lemma qParam_halveShift_axis (ht : 0 < t) :
    Function.Periodic.qParam 1 (halveShift (axisPoint t)) = (-rexp (-(π * t)) : ℝ) := by
  rw [qParam_halveShift, nome_axisPoint ht, ofReal_neg]

private lemma qParam_double_axis (ht : 0 < t) :
    Function.Periodic.qParam 1 (double (axisPoint t)) = (rexp (-(π * t)) ^ 4 : ℝ) := by
  rw [qParam_double, nome_axisPoint ht, ofReal_pow]

-- For `t > 0`, the value of `exp(2 π i τ)` at `τ = i t`.
lemma qParam_axisPoint (ht : 0 < t) :
    Function.Periodic.qParam 1 (axisPoint t) = (rexp (-(π * t)) ^ 2 : ℝ) := by
  rw [qParam_eq, nome_axisPoint ht, ofReal_pow]

-- For `t > 0`, the value `E₂(i t)` is the real number `axE t`.
lemma E2_axisPoint (ht : 0 < t) : E2 (axisPoint t) = axE t := (hasSum_E2_re (qParam_axisPoint ht)).1

-- For `t > 0`, the value `formV (i t)` is the real number `axV t`.
lemma formV_axisPoint (ht : 0 < t) : formV (axisPoint t) = axV t := by
  have h1 := (hasSum_E2_re (qParam_halve_axis ht)).1
  have h2 := (hasSum_E2_re (qParam_halveShift_axis ht)).1
  rw [axV, formV, h1, h2]
  norm_cast

-- For `t > 0`, the value `formW (i t)` is the real number `axW t`.
lemma formW_axisPoint (ht : 0 < t) : formW (axisPoint t) = axW t := by
  have h1 := (hasSum_E2_re (qParam_double_axis ht)).1
  have h2 := (hasSum_E2_re (qParam_halveShift_axis ht)).1
  rw [axW, formW, h1, h2]
  norm_cast

-- For `t > 0`, the value `E₄(i t)` is the real number `axP t`.
lemma E4_axisPoint (ht : 0 < t) : E₄ (axisPoint t) = axP t := by
  simp [E4_eq, formV_axisPoint ht, formW_axisPoint ht, axP]

-- For `t > 0`, the value `E₆(i t)` is the real number `axQ t`.
lemma E6_axisPoint (ht : 0 < t) : E₆ (axisPoint t) = axQ t := by
  simp [E6_eq, formV_axisPoint ht, formW_axisPoint ht, axQ]

-- For `t > 0`, the first term `16 exp(-π t)` of its expansion is at most `formV (i t)`.
lemma le_axV (ht : 0 < t) : 16 * rexp (-(π * t)) ≤ axV t := by
  have h1 := (hasSum_E2_re (qParam_halve_axis ht)).2
  have h2 := (hasSum_E2_re (qParam_halveShift_axis ht)).2
  have h3 : axV t = ((E2 (halveShift (axisPoint t))).re - (E2 (halve (axisPoint t))).re) / 3 := by
    simp [axV, formV]
  have h4 := (h2.sub h1).div_const 3
  rw [← h3] at h4
  have h5 := le_hasSum h4 1 fun m _ ↦ ?_
  · refine le_trans (le_of_eq ?_) h5
    simp
    ring
  · have hr : 0 ≤ rexp (-(π * t)) := (Real.exp_pos _).le
    rcases Nat.even_or_odd m with hm | hm
    · rw [hm.neg_pow, sub_self, zero_div]
    · rw [hm.neg_pow, ite_eq_right hm.pos.ne']
      have : 0 ≤ (σ 1 m : ℝ) * rexp (-(π * t)) ^ m := by positivity
      linarith

-- For `t > 0`, the value `formV (i t)` is positive.
lemma axV_pos (ht : 0 < t) : 0 < axV t := lt_of_lt_of_le (by positivity) (le_axV ht)

/-! ### The inversion -/

-- For `t > 0`, the value `formV (i / t)` in terms of `formW (i t)`.
lemma axV_inv (ht : 0 < t) : axV t⁻¹ = t ^ 2 * axW t :=
  ofReal_injective <| by
    rw [← formV_axisPoint (inv_pos.mpr ht), formV_neg_inv (axisPoint_inv ht), formW_axisPoint ht,
      coe_axisPoint ht]
    push_cast
    linear_combination (-(t ^ 2 * axW t) : ℂ) * I_sq

-- For `t > 0`, the value `formW (i / t)` in terms of `formV (i t)`.
lemma axW_inv (ht : 0 < t) : axW t⁻¹ = t ^ 2 * axV t := by
  have h := axV_inv (inv_pos.mpr ht)
  rw [inv_inv] at h
  rw [h, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_mul]

-- For `t > 0`, the value `formW (i t)` is positive.
lemma axW_pos (ht : 0 < t) : 0 < axW t := by
  have h := axV_pos (inv_pos.mpr ht)
  rw [axV_inv ht] at h
  exact pos_of_mul_pos_right h (sq_nonneg t)

-- For `t > 0`, the value `E₂(i / t)` in terms of `E₂(i t)`.
lemma axE_inv (ht : 0 < t) : axE t⁻¹ = -(t ^ 2 * axE t) + 6 * t / π :=
  ofReal_injective <| by
    rw [← E2_axisPoint (inv_pos.mpr ht), E2_neg_inv (axisPoint_inv ht), E2_axisPoint ht,
      coe_axisPoint ht]
    push_cast
    linear_combination (t ^ 2 * axE t - 6 / π * t : ℂ) * I_sq

/-! ### The differential equations -/

private lemma hasDerivAt_axis {F : ℍ → ℂ} (hF : MDiff F) {h : ℝ → ℝ}
    (hh : ∀ t, 0 < t → F (axisPoint t) = h t) (ht : 0 < t) {d : ℝ}
    (hd : D F (axisPoint t) = d) : HasDerivAt h (-(2 * π * d)) t := by
  have h1 : HasDerivAt (F ∘ ofComplex) (2 * π * I * d) (t * I) := by
    have h2 := (UpperHalfPlane.mdifferentiableAt_iff.mp (hF (axisPoint t))).hasDerivAt
    rw [coe_axisPoint ht] at h2
    refine h2.congr_deriv ?_
    rw [← hd, normalizedDerivOfComplex, coe_axisPoint ht, mul_inv_cancel_left₀
      (by simp [Real.pi_ne_zero])]
  have h3 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I t := by
    simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const I
  have h4 : HasDerivAt (fun s : ℝ ↦ (h s : ℂ)) ((-(2 * π * d) : ℝ) : ℂ) t := by
    refine ((h1.comp_of_eq t h3 rfl).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds ht] with s hs
      exact (hh s hs).symm
    · push_cast
      linear_combination (2 * π * d : ℂ) * I_sq
  have h5 : HasDerivAt (reCLM ∘ fun s : ℝ ↦ (h s : ℂ)) (-(2 * π * d)) t :=
    (reCLM.hasFDerivAt.comp_hasDerivAt t h4).congr_deriv (ofReal_re _)
  rwa [show (reCLM ∘ fun s : ℝ ↦ (h s : ℂ)) = h from funext fun s ↦ ofReal_re _] at h5

-- The derivative of `t ↦ formV (i t)` at `t > 0`.
lemma hasDerivAt_axV (ht : 0 < t) :
    HasDerivAt axV (-(2 * π * (axV t * (axE t + axV t + 2 * axW t) / 6))) t :=
  hasDerivAt_axis mdifferentiable_formV (fun _ ↦ formV_axisPoint) ht (by
    rw [D_formV, E2_axisPoint ht, formV_axisPoint ht, formW_axisPoint ht]; push_cast; rfl)

-- The derivative of `t ↦ formW (i t)` at `t > 0`.
lemma hasDerivAt_axW (ht : 0 < t) :
    HasDerivAt axW (-(2 * π * (axW t * (axE t - 2 * axV t - axW t) / 6))) t :=
  hasDerivAt_axis mdifferentiable_formW (fun _ ↦ formW_axisPoint) ht (by
    rw [D_formW, E2_axisPoint ht, formV_axisPoint ht, formW_axisPoint ht]; push_cast; rfl)

-- The derivative of `t ↦ E₂(i t)` at `t > 0`.
lemma hasDerivAt_axE (ht : 0 < t) :
    HasDerivAt axE (-(2 * π * ((axE t ^ 2 - axP t) / 12))) t :=
  hasDerivAt_axis E2_mdifferentiable (fun _ ↦ E2_axisPoint) ht (by
    rw [normalizedDerivOfComplex_E₂]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul]
    rw [E2_axisPoint ht, E4_axisPoint ht]
    push_cast
    ring)

-- The derivative of `t ↦ E₄(i t)` at `t > 0`.
lemma hasDerivAt_axP (ht : 0 < t) :
    HasDerivAt axP (-(2 * π * ((axE t * axP t - axQ t) / 3))) t := by
  have hv := hasDerivAt_axV ht
  have hw := hasDerivAt_axW ht
  refine (((hv.pow 2).add (hv.mul hw)).add (hw.pow 2)).congr_deriv ?_
  simp only [axP, axQ]
  push_cast
  ring

-- The derivative of `t ↦ E₆(i t)` at `t > 0`.
lemma hasDerivAt_axQ (ht : 0 < t) :
    HasDerivAt axQ (-(2 * π * ((axE t * axQ t - axP t ^ 2) / 2))) t := by
  have hv := hasDerivAt_axV ht
  have hw := hasDerivAt_axW ht
  refine ((((hv.const_mul 2).add hw).mul (hv.add (hw.const_mul 2))).mul
    (hw.sub hv)).div_const 2 |>.congr_deriv ?_
  simp only [axP, axQ, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  ring

-- For `t > 0`, the value `E₄(i / t)` in terms of `E₄(i t)`.
lemma axP_inv (ht : 0 < t) : axP t⁻¹ = t ^ 4 * axP t := by
  rw [axP, axP, axV_inv ht, axW_inv ht]; ring

-- For `t > 0`, the value `E₆(i / t)` in terms of `E₆(i t)`.
lemma axQ_inv (ht : 0 < t) : axQ t⁻¹ = -(t ^ 6 * axQ t) := by
  rw [axQ, axQ, axV_inv ht, axW_inv ht]; ring

/-! ### Expansions -/

-- For `t > 0` with `r = exp(-π t)` at most `1 / 20`, the first terms of the expansions in `r` of
-- `E₂`, `E₄`, `E₆`, `formV` and `formW` at `i t`, with explicit errors.
lemma axis_expansions (ht : 0 < t) {r : ℝ} (hr : rexp (-(π * t)) = r) (h : r ≤ 1 / 20) :
    |axE t - (1 - 24 * r ^ 2 - 72 * r ^ 4 - 96 * r ^ 6)| ≤ 480 * r ^ 8 ∧
    |axP t - (1 + 240 * r ^ 2 + 2160 * r ^ 4 + 6720 * r ^ 6)| ≤ 76800 * r ^ 8 ∧
    |axQ t - (1 - 504 * r ^ 2 - 16632 * r ^ 4 - 122976 * r ^ 6)| ≤ 2580480 * r ^ 8 ∧
    |axV t - (16 * r + 64 * r ^ 3)| ≤ 320 * r ^ 4 ∧
    |axW t - (1 - 8 * r + 24 * r ^ 2 - 32 * r ^ 3)| ≤ 200 * r ^ 4 := by
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hq : ‖((r ^ 2 : ℝ) : ℂ)‖ ≤ 1 / 20 := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have hq' := qParam_axisPoint ht
  have hn := nome_axisPoint ht
  rw [hr] at hq' hn
  have h1 := norm_E2_sub_le hq' hq
  have h2 := norm_E4_sub_le hq' hq
  have h3 := norm_E6_sub_le hq' hq
  have hn' : ‖nome (axisPoint t)‖ ≤ 1 / 20 := by
    rwa [hn, norm_real, Real.norm_of_nonneg hr0.le]
  have h4 := norm_formV_sub_le hn'
  have h5 := norm_formW_sub_le hn'
  rw [E2_axisPoint ht] at h1
  rw [E4_axisPoint ht] at h2
  rw [E6_axisPoint ht] at h3
  rw [formV_axisPoint ht, hn] at h4
  rw [formW_axisPoint ht, hn] at h5
  have e : ‖((r ^ 2 : ℝ) : ℂ)‖ ^ 4 = r ^ 8 := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]; ring
  rw [e] at h1 h2 h3
  rw [norm_real, Real.norm_of_nonneg hr0.le] at h4 h5
  have key : ∀ {x y B : ℝ} {z : ℂ}, ‖z‖ ≤ B → z = ((x - y : ℝ) : ℂ) → |x - y| ≤ B := by
    rintro x y B _ h rfl
    rwa [norm_real, Real.norm_eq_abs] at h
  exact ⟨key h1 (by push_cast; ring), key h2 (by push_cast; ring), key h3 (by push_cast; ring),
    key h4 (by push_cast; ring), key h5 (by push_cast; ring)⟩

private lemma tendsto_sq_mul_exp : Tendsto (fun t : ℝ ↦ t ^ 2 * rexp (-(π * t))) atTop (𝓝 0) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 2 Real.pi_pos).tendsto_div_nhds_zero
  refine h.congr fun t ↦ ?_
  rw [Real.exp_neg, div_eq_mul_inv]

private lemma tendsto_exp : Tendsto (fun t : ℝ ↦ rexp (-(π * t))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop Real.pi_pos)

private lemma tendsto_sq_mul_of_le {f : ℝ → ℝ}
    (hf : ∀ t, 0 < t → rexp (-(π * t)) ≤ 1 / 20 → |f t| ≤ 100 * rexp (-(π * t))) :
    Tendsto (fun t ↦ t ^ 2 * f t) atTop (𝓝 0) := by
  have h := tendsto_sq_mul_exp.const_mul 100
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_gt_atTop 0,
    tendsto_exp.eventually_le_const (show (0 : ℝ) < 1 / 20 by norm_num)] with t ht hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t)]
  nlinarith [hf t ht hr, sq_nonneg t]

private lemma pow_bounds {r : ℝ} (h0 : 0 < r) (h : r ≤ 1 / 20) :
    r ^ 2 ≤ r / 20 ∧ r ^ 3 ≤ r / 400 ∧ r ^ 4 ≤ r / 8000 ∧ r ^ 6 ≤ r / 8000 ∧ r ^ 8 ≤ r / 8000 := by
  have key : ∀ k : ℕ, r ^ (k + 1) ≤ r * (1 / 20) ^ k := fun k ↦ by
    rw [pow_succ']
    gcongr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith [key 1]
  · linarith [key 2]
  · linarith [key 3]
  · linarith [key 5]
  · linarith [key 7]

-- The difference `E₂(i t) - 1` is `o(t⁻²)` as `t → ∞`.
lemma tendsto_sq_mul_axE : Tendsto (fun t ↦ t ^ 2 * (axE t - 1)) atTop (𝓝 0) :=
  tendsto_sq_mul_of_le fun t ht hr ↦ by
    have h := abs_le.mp (axis_expansions ht rfl hr).1
    have hr0 := Real.exp_pos (-(π * t))
    generalize rexp (-(π * t)) = r at *
    obtain ⟨b2, b3, b4, b6, b8⟩ := pow_bounds hr0 hr
    have c2 : 0 < r ^ 2 := by positivity
    have c4 : 0 < r ^ 4 := by positivity
    have c6 : 0 < r ^ 6 := by positivity
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]

-- The function `formV (i t)` is `o(t⁻²)` as `t → ∞`.
lemma tendsto_sq_mul_axV : Tendsto (fun t ↦ t ^ 2 * axV t) atTop (𝓝 0) :=
  tendsto_sq_mul_of_le fun t ht hr ↦ by
    have h := abs_le.mp (axis_expansions ht rfl hr).2.2.2.1
    have hr0 := Real.exp_pos (-(π * t))
    generalize rexp (-(π * t)) = r at *
    obtain ⟨b2, b3, b4, b6, b8⟩ := pow_bounds hr0 hr
    have c3 : 0 < r ^ 3 := by positivity
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]

-- The difference `formW (i t) - 1` is `o(t⁻²)` as `t → ∞`.
lemma tendsto_sq_mul_axW : Tendsto (fun t ↦ t ^ 2 * (axW t - 1)) atTop (𝓝 0) :=
  tendsto_sq_mul_of_le fun t ht hr ↦ by
    have h := abs_le.mp (axis_expansions ht rfl hr).2.2.2.2
    have hr0 := Real.exp_pos (-(π * t))
    generalize rexp (-(π * t)) = r at *
    obtain ⟨b2, b3, b4, b6, b8⟩ := pow_bounds hr0 hr
    have c2 : 0 < r ^ 2 := by positivity
    have c3 : 0 < r ^ 3 := by positivity
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]

private lemma tendsto_of_sq_mul {f : ℝ → ℝ} (h : Tendsto (fun t ↦ t ^ 2 * f t) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) :=
  (h.div_atTop (tendsto_pow_atTop two_ne_zero)).congr' <|
    (eventually_ne_atTop 0).mono fun t ht ↦ mul_div_cancel_left₀ (f t) (pow_ne_zero 2 ht)

-- The limit of `E₂(i t)` as `t → ∞`.
lemma tendsto_axE : Tendsto axE atTop (𝓝 1) := by
  simpa using (tendsto_of_sq_mul tendsto_sq_mul_axE).add_const 1

-- The limit of `formV (i t)` as `t → ∞`.
lemma tendsto_axV : Tendsto axV atTop (𝓝 0) := tendsto_of_sq_mul tendsto_sq_mul_axV

-- The limit of `formW (i t)` as `t → ∞`.
lemma tendsto_axW : Tendsto axW atTop (𝓝 1) := by
  simpa using (tendsto_of_sq_mul tendsto_sq_mul_axW).add_const 1

end

end MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal
