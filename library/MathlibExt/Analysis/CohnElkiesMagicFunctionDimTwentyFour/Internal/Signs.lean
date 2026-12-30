/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal.Kernels

/-!
# Signs and values of the contour sums

For `c = 432 / π²`, the contour sum of the kernel `kernelK c` has nonnegative real part for `s > 4`
(`contourSum_plus_nonneg`), and the contour sum of `kernelK (-c)` has nonpositive real part for all
`s > 0` other than `2` (`contourSum_minus_nonpos`). For every `c`, the contour sum of `kernelK c`
has the value `-113218560 / π` at `s = 0` (`contourSum_kernel_zero`).
-/

open UpperHalfPlane hiding I
open Complex Filter ModularForm Set
open scoped Topology Real

namespace MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal

public section

variable {s t : ℝ}

/-! ### The kernel on the imaginary axis -/

/-- The real function of `t` whose product with `i` is the value of `kernelK c` at `i t`. -/
private noncomputable def axisKernel (c t : ℝ) : ℝ :=
  (t ^ 2 * numF (axE t) (axP t) (axQ t) - 6 * t / π * numA (axE t) (axP t) (axQ t) +
    36 / π ^ 2 * numB (axP t) (axQ t) + c * numG (axW t) (axV t)) / axD t ^ 2

private lemma ofComplex_line (t : ℝ) : ofComplex (line 0 t) = axisPoint t := by
  rw [line, axisPoint, ofReal_zero, zero_add]

private lemma kernelK_axis (c : ℝ) (ht : 0 < t) :
    kernelK c (ofComplex (line 0 t)) = I * axisKernel c t := by
  rw [ofComplex_line, kernelK, axisKernel, E2_axisPoint ht, E4_axisPoint ht, E6_axisPoint ht,
    formV_axisPoint ht, formW_axisPoint ht, discriminant_axisPoint ht, coe_axisPoint ht]
  simp only [numF, numA, numB, numG]
  push_cast
  congr 2
  linear_combination ((-t ^ 2 : ℂ) * (49 * axE t ^ 2 * axP t ^ 3 - 25 * axE t ^ 2 * axQ t ^ 2 -
    48 * axE t * axP t ^ 2 * axQ t - 25 * axP t ^ 4 + 49 * axP t * axQ t ^ 2) +
      6 * t / π * (2 * (49 * axP t ^ 3 - 25 * axQ t ^ 2) * axE t - 48 * axP t ^ 2 * axQ t)) * I_sq

private lemma numF_nonneg (ht : 0 < t) : 0 ≤ numF (axE t) (axP t) (axQ t) := by
  have hlim : Tendsto (fun t ↦ numF (axE t) (axP t) (axQ t) / numG (axV t) (axW t)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 3000 * rexp (-(π * t))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop Real.pi_pos)).const_mul 3000
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop (10 / (3 * π)), eventually_gt_atTop 0] with t h ht
    have hr := (exp_bounds (X := π * t) (by
      rw [div_le_iff₀ (by positivity)] at h; linarith)).1
    have hr0 := Real.exp_pos (-(π * t))
    have h2 := norm_numF_le (τ := axisPoint t) (by
      rwa [nome_axisPoint ht, norm_real, Real.norm_of_nonneg hr0.le])
    rw [E2_axisPoint ht, E4_axisPoint ht, E6_axisPoint ht, nome_axisPoint ht,
      show numF (axE t : ℂ) (axP t) (axQ t) = (numF (axE t) (axP t) (axQ t) : ℝ) by
        simp only [numF]; push_cast; rfl, norm_real, norm_pow, norm_real,
      Real.norm_of_nonneg hr0.le] at h2
    have hv := le_axV ht
    have hw := (abs_le.mp (axis_expansions ht rfl (hr.trans (by norm_num))).2.2.2.2).1
    have hG := numG_pos (axV_pos ht) (axW_pos ht)
    rw [norm_div, Real.norm_of_nonneg hG.le, div_le_iff₀ hG]
    generalize rexp (-(π * t)) = r at *
    have hw' : 1 / 2 ≤ axW t := by
      have h3 : r ^ 3 ≤ (1 / 28) ^ 3 := by gcongr
      have h4 : r ^ 4 ≤ (1 / 28) ^ 4 := by gcongr
      nlinarith [sq_nonneg r]
    have hv0 := axV_pos ht
    have h3 : (16 * r) ^ 5 * (7 * (1 / 2) ^ 2) ≤ numG (axV t) (axW t) := by
      unfold numG
      gcongr
      have : 0 ≤ 2 * axV t ^ 2 + 7 * axV t * axW t := by positivity
      nlinarith
    calc _ ≤ 4400000000 * (r ^ 2) ^ 3 := h2
      _ ≤ 3000 * r * ((16 * r) ^ 5 * (7 * (1 / 2) ^ 2)) := by
          nlinarith [pow_pos hr0 6]
      _ ≤ _ := by gcongr
  have h0 : 0 ≤ numF (axE t) (axP t) (axQ t) / numG (axV t) (axW t) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    exact antitoneOn_ratio ht (ht.trans_le hs) hs
  rwa [le_div_iff₀ (numG_pos (axV_pos ht) (axW_pos ht)), zero_mul] at h0

private lemma axisKernel_eq (c : ℝ) (ht : 0 < t) : axisKernel c t =
    (numF (axE t⁻¹) (axP t⁻¹) (axQ t⁻¹) + c * numG (axV t⁻¹) (axW t⁻¹)) /
      (t ^ 14 * axD t ^ 2) := by
  have := axD_pos ht
  rw [numF_inv ht, numG_inv ht, axisKernel]
  field_simp

private lemma axisKernel_nonneg (ht : 0 < t) : 0 ≤ axisKernel (432 / π ^ 2) t := by
  have h1 := numF_nonneg (inv_pos.mpr ht)
  have h2 := numG_pos (axV_pos (inv_pos.mpr ht)) (axW_pos (inv_pos.mpr ht))
  rw [axisKernel_eq _ ht]
  positivity

private lemma axisKernel_nonpos (ht : 0 < t) : axisKernel (-(432 / π ^ 2)) t ≤ 0 := by
  have h1 := numF_le_numG (inv_pos.mpr ht)
  rw [axisKernel_eq _ ht]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private lemma axisKernel_add_nonpos (ht : 0 < t) : axisKernel (-(432 / π ^ 2)) t +
    725760 / π * (t - 10 / (3 * π)) * (rexp (-(π * t)) ^ 2)⁻¹ ≤ 0 := by
  have hD := axD_pos ht
  rcases le_total (10 / (3 * π)) t with h | h
  · have h1 := late_bound h
    have h2 : axisKernel (-(432 / π ^ 2)) t +
        725760 / π * (t - 10 / (3 * π)) * (rexp (-(π * t)) ^ 2)⁻¹ =
        (t ^ 2 * numF (axE t) (axP t) (axQ t) - 6 * t / π * numA (axE t) (axP t) (axQ t) +
          36 / π ^ 2 * numB (axP t) (axQ t) - 432 / π ^ 2 * numG (axW t) (axV t) +
          725760 / π * (t - 10 / (3 * π)) * (axD t ^ 2 / rexp (-(π * t)) ^ 2)) / axD t ^ 2 := by
      rw [axisKernel]
      field_simp
      ring
    rw [h2]
    exact div_nonpos_of_nonpos_of_nonneg h1 (by positivity)
  · have h1 := axisKernel_nonpos ht
    have h2 : 725760 / π * (t - 10 / (3 * π)) * (rexp (-(π * t)) ^ 2)⁻¹ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by linarith)) (by positivity)
    linarith

/-! ### Growth of the kernels along horizontal lines -/

private lemma eventually_small {b : ℝ} (hb : 0 < b) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, C * (2 + T) ^ 2 * rexp (-(b * T)) ≤ ε := by
  have h1 : Tendsto (fun T : ℝ ↦ (2 + T) ^ 2 * rexp (-(b * (2 + T)))) atTop (𝓝 0) := by
    have h2 := (isLittleO_pow_exp_pos_mul_atTop 2 hb).tendsto_div_nhds_zero
    refine (h2.comp (tendsto_atTop_add_const_left atTop 2 tendsto_id)).congr fun T ↦ ?_
    simp only [Function.comp_apply, id]
    rw [Real.exp_neg, div_eq_mul_inv]
  have h2 := h1.const_mul (C * rexp (2 * b))
  rw [mul_zero] at h2
  filter_upwards [h2.eventually_le_const hε] with T hT
  refine le_trans (le_of_eq ?_) hT
  rw [show -(b * (2 + T)) = -(2 * b) + -(b * T) by ring, Real.exp_add, Real.exp_neg (2 * b)]
  field_simp

private lemma norm_line_le {x T : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hT : 0 ≤ T) :
    ‖line x T‖ ≤ 1 + T :=
  (norm_add_le _ _).trans (by simpa [abs_of_nonneg hT] using abs_le.mpr hx)

private lemma nome_line_inv {x T : ℝ} (hT : 0 < T) :
    (nome (ofComplex (line x T)) ^ 2)⁻¹ = cexp (-(2 * π * I * line x T)) := by
  rw [nome_ofComplex (by rwa [line_im]), ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

private lemma norm_principal_le {x T : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hT : 0 ≤ T) :
    ‖(-725760 / π * line x T + 2419200 * I / π ^ 2) * cexp (-(2 * π * I * line x T))‖ ≤
      1000000 * (2 + T) ^ 2 * rexp (2 * π * T) := by
  have h1 : ‖cexp (-(2 * π * I * line x T))‖ = rexp (2 * π * T) := by
    rw [Complex.norm_exp]
    congr 1
    simp [line]
  have h2 : ‖(-725760 / π : ℂ)‖ ≤ 362880 := by
    rw [norm_div, norm_neg, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      div_le_iff₀ Real.pi_pos]
    linarith [Real.two_le_pi]
  have h3 : ‖(2419200 * I / π ^ 2 : ℂ)‖ ≤ 604800 := by
    rw [norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat, norm_pow, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, div_le_iff₀ (by positivity)]
    nlinarith [Real.two_le_pi]
  have h4 := norm_line_le hx hT
  rw [norm_mul, h1]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  calc _ ≤ 362880 * (1 + T) + 604800 := by gcongr
    _ ≤ _ := by nlinarith

private lemma norm_cexp_line (s x T : ℝ) :
    ‖cexp (π * I * s * line x T)‖ = rexp (-(π * s * T)) := by
  rw [norm_cexp_pi_I, line_im]

private lemma norm_kernelK_line_sub_le {x T : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hT : 2 ≤ T) :
    ‖kernelK (-(432 / π ^ 2)) (ofComplex (line x T)) -
      (-725760 / π * line x T + 2419200 * I / π ^ 2) * cexp (-(2 * π * I * line x T))‖ ≤
        1000000000 * (2 + T) ^ 2 := by
  have hT0 : 0 < T := by linarith
  have h1 := norm_kernelK_sub_le (norm_nome_ofComplex_le (w := line x T) (by rwa [line_im]))
  rw [nome_line_inv hT0, coe_ofComplex (by rwa [line_im])] at h1
  refine h1.trans ?_
  have : 1 + ‖line x T‖ ≤ 2 + T := by linarith [norm_line_le hx hT0.le]
  gcongr

private lemma small_remainder (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (-1 : ℝ) 1, ‖(kernelK (-(432 / π ^ 2)) (ofComplex (line x T)) -
      (-725760 / π * line x T + 2419200 * I / π ^ 2) * cexp (-(2 * π * I * line x T))) *
        cexp (π * I * s * line x T)‖ ≤ ε := by
  filter_upwards [eventually_small (mul_pos Real.pi_pos hs) 1000000000 hε, eventually_ge_atTop 2]
    with T h1 hT x hx
  rw [norm_mul, norm_cexp_line]
  exact (mul_le_mul_of_nonneg_right (norm_kernelK_line_sub_le hx hT) (Real.exp_pos _).le).trans h1

private lemma norm_kernelK_line_le {x T : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hT : 2 ≤ T) :
    ‖kernelK (-(432 / π ^ 2)) (ofComplex (line x T))‖ ≤
      1001000000 * (2 + T) ^ 2 * rexp (2 * π * T) := by
  have h1 := norm_add_le _ _ |>.trans (add_le_add (norm_kernelK_line_sub_le hx hT)
    (norm_principal_le hx (by linarith : 0 ≤ T)))
  rw [sub_add_cancel] at h1
  have h2 : 1 ≤ rexp (2 * π * T) := Real.one_le_exp (by positivity)
  have h3 : 0 ≤ (2 + T) ^ 2 := by positivity
  nlinarith

private lemma small_minus (hs : 2 < s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (-1 : ℝ) 1, ‖(kernelK (-(432 / π ^ 2)) (ofComplex (line x T)) -
      (0 * line x T + 0) * cexp (-(2 * π * I * line x T))) * cexp (π * I * s * line x T)‖ ≤ ε := by
  filter_upwards [eventually_small (mul_pos Real.pi_pos (sub_pos.mpr hs)) 1001000000 hε,
    eventually_ge_atTop 2] with T h1 hT x hx
  rw [zero_mul, zero_add, zero_mul, sub_zero, norm_mul, norm_cexp_line]
  refine (mul_le_mul_of_nonneg_right (norm_kernelK_line_le hx hT) (Real.exp_pos _).le).trans
    (le_trans (le_of_eq ?_) h1)
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

private lemma norm_kernelK_plus_line_le {x T : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hT : 2 ≤ T) :
    ‖kernelK (432 / π ^ 2) (ofComplex (line x T))‖ ≤
      2000000000 * (2 + T) ^ 2 * rexp (4 * π * T) := by
  have hT0 : 0 < T := by linarith
  have hn := norm_nome_ofComplex_le (w := line x T) (by rwa [line_im])
  have h1 := norm_kernelK_line_le hx hT
  have h2 := norm_numG_swap_le hn
  have h3 := norm_inv_discriminant_sq_le hn
  have h4 : 2 * (‖nome (ofComplex (line x T)) ^ 2‖ ^ 2)⁻¹ = 2 * rexp (4 * π * T) := by
    rw [norm_pow, norm_nome_ofComplex (by rwa [line_im]), line_im, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 2
    push_cast
    ring
  rw [h4] at h3
  have h5 : ‖(864 / π ^ 2 : ℂ)‖ ≤ 216 := by
    rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat,
      div_le_iff₀ (by positivity)]
    nlinarith [Real.two_le_pi]
  have e : kernelK (432 / π ^ 2) (ofComplex (line x T)) =
      kernelK (-(432 / π ^ 2)) (ofComplex (line x T)) + I * (864 / π ^ 2 *
        (numG (formW (ofComplex (line x T))) (formV (ofComplex (line x T))) *
          (discriminant (ofComplex (line x T)) ^ 2)⁻¹)) := by
    rw [kernelK, kernelK]
    ring
  have h6 : rexp (2 * π * T) ≤ rexp (4 * π * T) := by
    gcongr
    norm_num
  have h7 : 1 ≤ (2 + T) ^ 2 := by nlinarith
  have h8 := Real.exp_pos (4 * π * T)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, one_mul, norm_mul, norm_mul (numG _ _)]
  calc _ ≤ 1001000000 * (2 + T) ^ 2 * rexp (4 * π * T) + 216 * (10 * (2 * rexp (4 * π * T))) := by
        gcongr
        exact h1.trans (by gcongr)
    _ ≤ _ := by nlinarith

private lemma small_plus (hs : 4 < s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (-1 : ℝ) 1, ‖(kernelK (432 / π ^ 2) (ofComplex (line x T)) -
      (0 * line x T + 0) * cexp (-(2 * π * I * line x T))) * cexp (π * I * s * line x T)‖ ≤ ε := by
  filter_upwards [eventually_small (mul_pos Real.pi_pos (sub_pos.mpr hs)) 2000000000 hε,
    eventually_ge_atTop 2] with T h1 hT x hx
  rw [zero_mul, zero_add, zero_mul, sub_zero, norm_mul, norm_cexp_line]
  refine (mul_le_mul_of_nonneg_right (norm_kernelK_plus_line_le hx hT) (Real.exp_pos _).le).trans
    (le_trans (le_of_eq ?_) h1)
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

private lemma small_difference (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (-1 : ℝ) 1, ‖kernelK c (ofComplex (line x T)) -
      kernelK c (ofComplex (line x T - 1)) -
        (-113218560 / π + -725760 / π * cexp (-(2 * π * I * line x T)))‖ ≤ ε := by
  filter_upwards [eventually_small Real.pi_pos (40000000000 + 200000000 * ‖c‖) hε,
    eventually_ge_atTop 2] with T h1 hT x hx
  have hT0 : 0 < T := by linarith
  have hw : 0 < (line x T).im := by rwa [line_im]
  have h2 := norm_kernelK_sub_kernelK_le (norm_nome_ofComplex_le (w := line x T)
    (by rwa [line_im])) (σ := ofComplex (line x T - 1))
    (by rw [coe_ofComplex hw, coe_ofComplex (by simpa using hw)]) c
  rw [nome_line_inv hT0, coe_ofComplex hw, norm_nome_ofComplex hw, line_im] at h2
  refine h2.trans (le_trans ?_ h1)
  have := norm_line_le hx hT0.le
  gcongr
  nlinarith

/-! ### The contour sums -/

-- For `s > 4`, the contour sum of the kernel `kernelK (432 / π²)` has nonnegative real part.
lemma contourSum_plus_nonneg (hs : 4 < s) :
    0 ≤ (contourSum 12 (fun w ↦ kernelL (432 / π ^ 2) (ofComplex w))
      (fun w ↦ kernelL (-(432 / π ^ 2)) (ofComplex w)) s).re := by
  have h := contourSum_sign (kernelTriple (432 / π ^ 2)) (by linarith) (by linarith)
    (fun ε hε ↦ small_plus hs hε) (g := axisKernel (432 / π ^ 2)) 1 (fun t ht ↦ by
      rw [zero_mul, zero_add, zero_mul, sub_zero, ← kernelK_axis _ ht]; push_cast; rfl)
    (fun t ht ↦ by rw [one_mul]; exact axisKernel_nonneg ht) (by simp)
  rwa [one_mul] at h

private lemma principal_eq (t : ℝ) :
    (-725760 / π * line 0 t + 2419200 * I / π ^ 2) * cexp (-(2 * π * I * line 0 t)) =
      I * ((-(725760 / π * (t - 10 / (3 * π)) * (rexp (-(π * t)) ^ 2)⁻¹) : ℝ) : ℂ) := by
  have h1 : cexp (-(2 * π * I * line 0 t)) = (((rexp (-(π * t)) ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg, ofReal_exp]
    congr 1
    simp only [line]
    push_cast
    linear_combination (-2 * π * t : ℂ) * I_sq
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [h1]
  simp only [line]
  push_cast
  field_simp
  ring

-- For `s > 0` with `s ≠ 2`, the contour sum of the kernel `kernelK (-432 / π²)` has nonpositive
-- real part.
lemma contourSum_minus_nonpos (hs : 0 < s) (hs2 : s ≠ 2) :
    (contourSum 12 (fun w ↦ kernelL (-(432 / π ^ 2)) (ofComplex w))
      (fun w ↦ kernelL (432 / π ^ 2) (ofComplex w)) s).re ≤ 0 := by
  have hT := kernelTriple (-(432 / π ^ 2))
  rw [neg_neg] at hT
  have hc : ∀ t, 0 < t → kernelK (-(432 / π ^ 2)) (ofComplex (line 0 t)) =
      I * axisKernel (-(432 / π ^ 2)) t := fun _ ht ↦ by
    rw [← kernelK_axis _ ht]; push_cast; rfl
  rcases lt_or_gt_of_ne hs2 with h2 | h2
  · have h := contourSum_sign hT hs.le hs2 (fun ε hε ↦ small_remainder hs hε)
      (g := fun t ↦ axisKernel (-(432 / π ^ 2)) t +
        725760 / π * (t - 10 / (3 * π)) * (rexp (-(π * t)) ^ 2)⁻¹) (-1) (fun t ht ↦ by
        rw [principal_eq, hc t ht]
        push_cast
        ring) (fun t ht ↦ by linarith [axisKernel_add_nonpos ht]) ?_
    · linarith
    · have hs3 : s - 2 ≠ 0 := sub_ne_zero.mpr hs2
      have hs4 : (s : ℂ) - 2 ≠ 0 := by exact_mod_cast hs3
      have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      have e : (2419200 * I / π ^ 2 / (π * I * (s - 2)) - -725760 / π / (π * I * (s - 2)) ^ 2 : ℂ) =
          (((2419200 * (s - 2) - 725760) / (π ^ 3 * (s - 2) ^ 2) : ℝ) : ℂ) := by
        push_cast
        field_simp
        rw [I_sq]
        ring
      rw [e, ofReal_re]
      have : (2419200 * (s - 2) - 725760) / (π ^ 3 * (s - 2) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith
  · have h := contourSum_sign hT hs.le hs2 (fun ε hε ↦ small_minus h2 hε)
      (g := axisKernel (-(432 / π ^ 2))) (-1) (fun t ht ↦ by
        rw [zero_mul, zero_add, zero_mul, sub_zero, hc t ht])
      (fun t ht ↦ by linarith [axisKernel_nonpos ht]) (by simp)
    linarith

-- The contour sum of the kernel `kernelK c` has the value `-113218560 / π` at `s = 0`.
lemma contourSum_kernel_zero (c : ℂ) :
    contourSum 12 (fun w ↦ kernelL c (ofComplex w)) (fun w ↦ kernelL (-c) (ofComplex w)) 0 =
      -113218560 / π :=
  contourSum_zero (kernelTriple c) fun _ hε ↦ small_difference c hε

end

end MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal
