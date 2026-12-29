/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.Chudnovsky.FixedPoint
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Eisenstein values at the CM point

At `τ' = 1/2 + i√163/2` the nome `q' = -e^{-π√163}` is real, so `E₂(τ')`, `E₄(τ')`, `E₆(τ')`
are real (q-expansions); `E₄(τ')`, `E₆(τ')` are positive (`|q'| < 10⁻¹⁷`), and
`E₆² = E₄³ - 1728Δ` with `j(τ') = -640320³` gives `E₆² = E₄³ (1 + 1728/640320³)`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open Complex ArithmeticFunction
open scoped Real ArithmeticFunction.sigma

noncomputable section

-- The nome `q' = e^{2πiτ'} = -e^{-π√163}` at `τ'`.
private def qP : ℝ := -Real.exp (-(π * √163))

private lemma cexp_tauP : cexp (2 * π * I * tauP) = (qP : ℂ) := by
  have h : 2 * π * I * tauP = ((-(π * √163) : ℝ) : ℂ) + π * I := by
    unfold tauP
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, qP]
  push_cast
  ring

-- `|q'| < 10⁻⁵`, from `π√163 ≥ 12` and `e¹² > 2.7¹²`.
private lemma abs_qP_lt : |qP| < 1 / 10 ^ 5 := by
  have h1 : (12 : ℝ) ≤ π * √163 := by
    have hs : (4 : ℝ) ≤ √163 := by
      rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [Real.pi_gt_three]
  have h2 : (10 : ℝ) ^ 5 < Real.exp 12 := by
    have : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have := Real.exp_one_gt_d9
    calc (10 : ℝ) ^ 5 < 2.7 ^ 12 := by norm_num
      _ ≤ Real.exp 1 ^ 12 := by gcongr; linarith
  rw [qP, abs_neg, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(π * √163)) ≤ Real.exp (-12) := Real.exp_le_exp.2 (by linarith)
    _ = 1 / Real.exp 12 := by rw [Real.exp_neg, one_div]
    _ < 1 / 10 ^ 5 := by gcongr

private lemma ofComplex_tauP_coe :
    ((UpperHalfPlane.ofComplex tauP : UpperHalfPlane) : ℂ) = tauP := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos tauP_im_pos]

-- The `q`-expansion of the level-one Eisenstein series at `τ'` is a real series.
private lemma E_tauP {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    ModularForm.E hk (UpperHalfPlane.ofComplex tauP) =
      ((1 - (2 * k / bernoulli k : ℝ) * ∑' n : ℕ+, (σ (k - 1) n : ℝ) * qP ^ (n : ℕ) : ℝ) :
        ℂ) := by
  rw [EisensteinSeries.q_expansion_bernoulli hk hk2, ofComplex_tauP_coe, cexp_tauP]
  push_cast
  simp_rw [zpow_natCast]

private lemma tsum_geom_pnat_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    HasSum (fun n : ℕ+ => x ^ (n : ℕ)) (x / (1 - x)) ∧ x / (1 - x) ≤ 2 * x := by
  refine ⟨?_, ?_⟩
  · have h := (hasSum_geometric_of_lt_one h0 (by linarith)).mul_left x
    have h' : HasSum (fun n : ℕ => x ^ (n + 1)) (x / (1 - x)) := by
      convert h using 1
      · ext n; ring
      · exact div_eq_mul_inv _ _
    exact (hasSum_pnat_iff_hasSum_succ (f := fun n => x ^ n)).2 h'
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

-- The tail bound `|∑ σ_j(n) q'ⁿ| ≤ 128 |q'|`, from `σ_j(n) ≤ n⁶ ≤ 64ⁿ` for `j ≤ 5`.
private lemma abs_tsum_sigma_le {j : ℕ} (hj : j ≤ 5) :
    |∑' n : ℕ+, (σ j n : ℝ) * qP ^ (n : ℕ)| ≤ 128 * |qP| := by
  set x := 64 * |qP| with hx
  have hq := abs_qP_lt
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by rw [hx]; linarith
  obtain ⟨hs, hle⟩ := tsum_geom_pnat_le hx0 hx1
  have hb : ∀ n : ℕ+, ‖(σ j n : ℝ) * qP ^ (n : ℕ)‖ ≤ x ^ (n : ℕ) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast, hx, mul_pow]
    gcongr
    have h1 : σ j n ≤ (n : ℕ) ^ (j + 1) := sigma_le_pow_succ j n
    have h2 : (n : ℕ) ^ (j + 1) ≤ (n : ℕ) ^ 6 := Nat.pow_le_pow_right n.pos (by omega)
    have h3 : (n : ℕ) ^ 6 ≤ 64 ^ (n : ℕ) := by
      rw [show (64 : ℕ) = 2 ^ 6 by rfl, ← pow_mul, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6
    exact_mod_cast h1.trans (h2.trans h3)
  rw [← Real.norm_eq_abs]
  calc ‖∑' n : ℕ+, (σ j n : ℝ) * qP ^ (n : ℕ)‖ ≤ x / (1 - x) := tsum_of_norm_bounded hs hb
    _ ≤ 2 * x := hle
    _ = 128 * |qP| := by rw [hx]; ring

private lemma E4c_tauP_eq :
    E4c tauP = ((1 + 240 * ∑' n : ℕ+, (σ 3 n : ℝ) * qP ^ (n : ℕ) : ℝ) : ℂ) := by
  have h : E4c tauP = _ := E_tauP (k := 4) (by norm_num) ⟨2, rfl⟩
  rw [h, show bernoulli 4 = -1 / 30 by decide +kernel]
  norm_num

private lemma E6c_tauP_eq :
    E6c tauP = ((1 - 504 * ∑' n : ℕ+, (σ 5 n : ℝ) * qP ^ (n : ℕ) : ℝ) : ℂ) := by
  have h : E6c tauP = _ := E_tauP (k := 6) (by norm_num) ⟨3, rfl⟩
  rw [h, show bernoulli 6 = 1 / 42 by decide +kernel]
  norm_num

private lemma E2c_tauP_eq :
    E2c tauP = ((1 - 24 * ∑' n : ℕ+, (σ 1 n : ℝ) * qP ^ (n : ℕ) : ℝ) : ℂ) := by
  have h : E2c tauP = EisensteinSeries.E2 (UpperHalfPlane.ofComplex tauP) := rfl
  rw [h, EisensteinSeries.E2_eq_tsum_cexp, ofComplex_tauP_coe, cexp_tauP]
  push_cast
  rfl

/-- **$E_4(\tau')$ is real.** The nome $q' = -e^{-\pi\sqrt{163}}$ at $\tau'$ is real, and so is
the $q$-expansion $E_4 = 1 + 240 \sum_{n \ge 1} \sigma_3(n) q^n$. -/
theorem E4c_tauP_ofReal : E4c tauP = ((E4c tauP).re : ℂ) := by
  rw [E4c_tauP_eq, ofReal_re]

/-- **$E_6(\tau')$ is real**, by its $q$-expansion
$E_6 = 1 - 504 \sum_{n \ge 1} \sigma_5(n) q^n$ at the real nome $q'$. -/
theorem E6c_tauP_ofReal : E6c tauP = ((E6c tauP).re : ℂ) := by
  rw [E6c_tauP_eq, ofReal_re]

/-- **$E_2(\tau')$ is real**, by its $q$-expansion
$E_2 = 1 - 24 \sum_{n \ge 1} \sigma_1(n) q^n$ at the real nome $q'$. -/
theorem E2c_tauP_ofReal : E2c tauP = ((E2c tauP).re : ℂ) := by
  rw [E2c_tauP_eq, ofReal_re]

/-- **$E_4(\tau')$ is positive**, since $|q'| < 10^{-5}$ and $\sigma_3(n) \le 64^n$. -/
theorem E4c_tauP_re_pos : 0 < (E4c tauP).re := by
  rw [E4c_tauP_eq, ofReal_re]
  have h := abs_le.1 (abs_tsum_sigma_le (j := 3) (by norm_num))
  have hq := abs_qP_lt
  nlinarith

/-- **$E_6(\tau')$ is positive**, since $|q'| < 10^{-5}$ and $\sigma_5(n) \le 64^n$. -/
theorem E6c_tauP_re_pos : 0 < (E6c tauP).re := by
  rw [E6c_tauP_eq, ofReal_re]
  have h := abs_le.1 (abs_tsum_sigma_le (j := 5) (by norm_num))
  have hq := abs_qP_lt
  nlinarith

/-- **The discriminant relation at $\tau'$.** $E_6^2 = E_4^3\,(1 + 1728/640320^3)$. -/
theorem E6c_sq_tauP :
    (E6c tauP).re ^ 2 = (E4c tauP).re ^ 3 * (1 + 1728 / 640320 ^ 3) := by
  have hD := Deltac_ne_zero tauP_im_pos
  have hJ : E4c tauP ^ 3 = J0 * Deltac tauP := (div_eq_iff hD).1 kleinJ_tauP
  have h6 := E6c_sq tauP_im_pos
  have hc : (((E6c tauP).re ^ 2 : ℝ) : ℂ) =
      (((E4c tauP).re ^ 3 * (1 + 1728 / 640320 ^ 3) : ℝ) : ℂ) := by
    push_cast
    rw [← E4c_tauP_ofReal, ← E6c_tauP_ofReal, h6]
    unfold J0 at hJ
    linear_combination -(1728 / 640320 ^ 3 : ℂ) * hJ
  exact_mod_cast hc

end

end MathlibExt.Analysis.Ramanujan.Chudnovsky
