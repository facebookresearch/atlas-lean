/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.Chudnovsky.Fricke
public import MathlibExt.Analysis.Ramanujan.Chudnovsky.TauPValues

/-!
# The Chudnovsky series at `w₀ = 1/j(τ')`

With `j(τ') = -640320³`, `w₀ = -1/640320³ = 1/j(τ')`. Fricke's identity gives
`F(w₀) = E₄(τ')^{1/2}` (the positive root, since `F(w₀) > 0`), and differentiating
`F(1/j(z))² = E₄(z)` at `τ'` with `(1/j)' = 2πi E₆/(E₄ j)` and Ramanujan's formula for `E₄`
gives `w₀ F'(w₀) = F(w₀) (E₂E₄ - E₆)/(6E₆)` at `τ'`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open Complex Filter
open scoped Real Topology

noncomputable section

-- `|w₀| < 1/1728`.
private lemma norm_w0_lt : ‖(-1 / 640320 ^ 3 : ℝ)‖ < 1728⁻¹ := by
  norm_num [Real.norm_eq_abs, abs_div]

-- `1/j(τ') = w₀`.
private lemma inv_kleinJ_tauP : (kleinJ tauP)⁻¹ = ((-1 / 640320 ^ 3 : ℝ) : ℂ) := by
  rw [kleinJ_tauP, J0]
  push_cast
  ring

-- `Im τ' = √163/2 > 2`.
private lemma two_lt_tauP_im : 2 < tauP.im := by
  have h : (4 : ℝ) < √163 := Real.lt_sqrt_of_sq_lt (by norm_num)
  simp [tauP]
  linarith

-- `F(w₀) > 0`: `|F(w₀) - 1| ≤ x/(1 - x)` with `x = 1728/640320³`, from `c_n ≤ 1728ⁿ`.
private lemma chudnovskyF_w0_pos : 0 < chudnovskyF (-1 / 640320 ^ 3 : ℝ) := by
  set x : ℝ := 1728 / 640320 ^ 3 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by norm_num [hx]
  have h1 := (hasSum_nat_add_iff' 1).2 (hasSum_chudnovskyF (𝕜 := ℝ) norm_w0_lt)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at h1
  have hg : HasSum (fun n : ℕ => x * x ^ n) (x * (1 - x)⁻¹) :=
    (hasSum_geometric_of_lt_one hx0 hx1).mul_left x
  have hb : ∀ n : ℕ,
      ‖(chudnovskyCoeff (n + 1) : ℝ) * (-1 / 640320 ^ 3 : ℝ) ^ (n + 1)‖ ≤ x * x ^ n := by
    intro n
    have hc : (chudnovskyCoeff (n + 1) : ℝ) ≤ 1728 ^ (n + 1) := by
      exact_mod_cast chudnovskyCoeff_le (n + 1)
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), ← pow_succ']
    calc (chudnovskyCoeff (n + 1) : ℝ) * |(-1 / 640320 ^ 3 : ℝ)| ^ (n + 1)
        ≤ 1728 ^ (n + 1) * |(-1 / 640320 ^ 3 : ℝ)| ^ (n + 1) := by gcongr
      _ = x ^ (n + 1) := by rw [hx, ← mul_pow]; norm_num [abs_div]
  have hle := tsum_of_norm_bounded hg hb
  have hc0 : (chudnovskyCoeff 0 : ℝ) = 1 := by norm_num [chudnovskyCoeff]
  rw [h1.tsum_eq, Real.norm_eq_abs, hc0] at hle
  have hxx : x * (1 - x)⁻¹ < 1 := by norm_num [hx]
  linarith [(abs_le.1 hle).1]

/-- **$F$ commutes with the inclusion $\mathbb{R} \to \mathbb{C}$.** For real $x$, the real
value $F(x)$, cast to $\mathbb{C}$, is $F$ computed in $\mathbb{C}$ at $x$. -/
theorem ofReal_chudnovskyF (x : ℝ) : ((chudnovskyF x : ℝ) : ℂ) = chudnovskyF (x : ℂ) := by
  simp only [chudnovskyF, Complex.ofReal_tsum]
  push_cast
  rfl

-- `F(1/j(z))² = E₄(z)` near `τ'`.
private lemma eventuallyEq_E4c :
    E4c =ᶠ[𝓝 tauP] fun z => chudnovskyF (kleinJ z)⁻¹ ^ 2 := by
  have ho : IsOpen {z : ℂ | 2 < z.im} := isOpen_lt continuous_const continuous_im
  filter_upwards [ho.mem_nhds two_lt_tauP_im] with z hz
  exact (chudnovskyF_inv_kleinJ_sq (le_of_lt hz)).symm

-- `F(w₀)² = E₄(τ')`.
private lemma chudnovskyF_w0_sq : chudnovskyF (-1 / 640320 ^ 3 : ℝ) ^ 2 = (E4c tauP).re := by
  have h := chudnovskyF_inv_kleinJ_sq two_lt_tauP_im.le
  rw [inv_kleinJ_tauP, ← ofReal_chudnovskyF, E4c_tauP_ofReal, ← Complex.ofReal_pow] at h
  exact Complex.ofReal_injective h

/-- **The series at $w_0$.** $F(-1/640320^3) = \sqrt{E_4(\tau')}$. -/
theorem chudnovskyF_w0 : chudnovskyF (-1 / 640320 ^ 3 : ℝ) = √(E4c tauP).re := by
  rw [← chudnovskyF_w0_sq, Real.sqrt_sq chudnovskyF_w0_pos.le]

/-- **$F'$ commutes with the inclusion $\mathbb{R} \to \mathbb{C}$.** For real $x$ with
$|x| < 1/1728$, the real derivative $F'(x)$, cast to $\mathbb{C}$, is the complex derivative of
$F$ at $x$. -/
theorem ofReal_deriv_chudnovskyF {x : ℝ} (hx : ‖x‖ < 1728⁻¹) :
    ((deriv chudnovskyF x : ℝ) : ℂ) = deriv chudnovskyF (x : ℂ) := by
  have hx' : ‖(x : ℂ)‖ < 1728⁻¹ := by rwa [Complex.norm_real]
  rw [deriv_chudnovskyF hx, deriv_chudnovskyF hx', Complex.ofReal_tsum]
  push_cast
  rfl

/-- **The derivative series at $w_0$.**
$w_0 F'(w_0) = \sqrt{E_4(\tau')}\,(E_2 E_4 - E_6)/(6 E_6)$ at $\tau'$. -/
theorem w0_mul_deriv_chudnovskyF_w0 :
    (-1 / 640320 ^ 3 : ℝ) * deriv chudnovskyF (-1 / 640320 ^ 3 : ℝ) =
      √(E4c tauP).re * ((E2c tauP).re * (E4c tauP).re - (E6c tauP).re) /
        (6 * (E6c tauP).re) := by
  set w : ℝ := -1 / 640320 ^ 3 with hw
  have hz : 0 < tauP.im := tauP_im_pos
  have h4 : E4c tauP ≠ 0 := by
    rw [E4c_tauP_ofReal]; exact_mod_cast E4c_tauP_re_pos.ne'
  have hj0 : kleinJ tauP ≠ 0 := by
    rw [kleinJ_tauP, J0]; norm_num
  have hwn : ‖(kleinJ tauP)⁻¹‖ < 1728⁻¹ := norm_inv_kleinJ_lt two_lt_tauP_im.le
  -- the derivative of `z ↦ F(1/j(z))²` at `τ'`
  have hJ := (hasDerivAt_kleinJ hz h4).inv hj0
  have hF := (analyticAt_chudnovskyF hwn).differentiableAt.hasDerivAt.comp tauP hJ
  have hsq := (hF.pow 2).congr_of_eventuallyEq eventuallyEq_E4c
  have huniq := hsq.unique (hasDerivAt_E4c hz)
  simp only [Function.comp_apply, Pi.inv_apply] at huniq
  rw [inv_kleinJ_tauP, ← ofReal_chudnovskyF, ← ofReal_deriv_chudnovskyF norm_w0_lt, kleinJ_tauP, J0,
    E2c_tauP_ofReal, E4c_tauP_ofReal, E6c_tauP_ofReal] at huniq
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h6 : ((E6c tauP).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E6c_tauP_re_pos.ne'
  have h4' : ((E4c tauP).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E4c_tauP_re_pos.ne'
  rw [← hw] at huniq
  set a := chudnovskyF w
  set d := deriv chudnovskyF w
  push_cast at huniq
  field_simp at huniq
  have key : -(2 * a * d * (E6c tauP).re * 3) =
      640320 ^ 3 * (E4c tauP).re * ((E4c tauP).re * (E2c tauP).re - (E6c tauP).re) := by
    apply Complex.ofReal_injective
    push_cast
    linear_combination huniq
  have ha : 0 < a := chudnovskyF_w0_pos
  have ha2 : a ^ 2 = (E4c tauP).re := chudnovskyF_w0_sq
  rw [← chudnovskyF_w0, eq_div_iff (by linarith [E6c_tauP_re_pos])]
  refine mul_left_cancel₀ ha.ne' ?_
  rw [hw]
  linear_combination (1 / 640320 ^ 3) * key -
    ((E2c tauP).re * (E4c tauP).re - (E6c tauP).re) * ha2

end

end MathlibExt.Analysis.Ramanujan.Chudnovsky
