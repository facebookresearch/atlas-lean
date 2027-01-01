/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomMatrix.TracyWidom.LogDerivative

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Differential equations at the end point

The functions of `t` built from the truncated Laguerre polynomials which are rescaled at the
largest eigenvalue of the Wishart matrix, their differential equations and their limits as
`t → ∞`.

## Main definitions

* `topVal`, `compVal`, `edgeCoeff` : the functions.

## Main results

* `hasDerivAt_topVal`, `hasDerivAt_compVal`, `hasDerivAt_t_mul_endDensity`,
  `hasDerivAt_edgeCoeff` : the differential equations.
* `tendsto_log_topVal`, `tendsto_edgeCoeff` : the limits.
-/

@[expose] public section

open Polynomial MeasureTheory Set Filter Topology

namespace MathlibExt.Probability.TracyWidom

noncomputable section

variable (b : ℕ)

/-- The function `√t · t^b e^{-t/2} E_{j+1}(t) / √h_{j+1}(t)`, where `E_i = endVal (2 * b + 1) i`
and `h_i = normSqT (2 * b + 1) i`. -/
def topVal (j : ℕ) (t : ℝ) : ℝ :=
  √t * halfWeight b t * endVal (2 * b + 1) (j + 1) t / √(normSqT (2 * b + 1) (j + 1) t)

/-- The function `√t · t^b e^{-t/2} √h_{j+1}(t) E_j(t) / h_j(t)`, where `E_i = endVal (2 * b + 1) i`
and `h_i = normSqT (2 * b + 1) i`. -/
def compVal (j : ℕ) (t : ℝ) : ℝ :=
  √t * halfWeight b t * √(normSqT (2 * b + 1) (j + 1) t) * endVal (2 * b + 1) j t
      / normSqT (2 * b + 1) j t

/-- The function `c_{j+1}(t) √h_{j+1}(t)`, where `c_i = leadCoeff b i` and
`h_i = normSqT (2 * b + 1) i`. -/
def edgeCoeff (j : ℕ) (t : ℝ) : ℝ := leadCoeff b (j + 1) t * √(normSqT (2 * b + 1) (j + 1) t)

-- Derivative of the end-point value, in terms of the next one.
private lemma hasDerivAt_endVal' (α : ℕ) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    HasDerivAt (endVal α j)
        (((j + t - diagCoeff α j t) * endVal α j t - endVal α (j + 1) t) / t) t := by
  rcases j with _ | j
  · have : endVal α 0 = fun _ => 1 := funext fun s => endVal_zero α s
    rw [endVal_one α ht, endVal_zero, this]
    refine (hasDerivAt_const t (1:ℝ)).congr_deriv ?_
    push_cast; ring
  · refine (hasDerivAt_endVal α ht j).congr_deriv ?_
    rw [endVal_succ α ht]
    push_cast; ring

variable {b}

/-- For `t > 0`, the number `topVal b j t` is positive. -/
lemma topVal_pos {t : ℝ} (ht : 0 < t) (j : ℕ) : 0 < topVal b j t := by
  have h1 := halfWeight_pos b ht
  have h2 := endVal_pos (2 * b + 1) ht (j + 1)
  have h3 := normSqT_pos (2 * b + 1) ht (j + 1)
  unfold topVal; positivity

/-- For `t > 0`, the number `compVal b j t` is positive. -/
lemma compVal_pos {t : ℝ} (ht : 0 < t) (j : ℕ) : 0 < compVal b j t := by
  have h1 := halfWeight_pos b ht
  have h2 := endVal_pos (2 * b + 1) ht j
  have h3 := normSqT_pos (2 * b + 1) ht (j + 1)
  have h4 := normSqT_pos (2 * b + 1) ht j
  unfold compVal; positivity

private lemma topVal_mul_compVal {t : ℝ} (ht : 0 < t) (j : ℕ) : topVal b j t * compVal b j t
    = laguerreWeight (2 * b + 1) t * endVal (2 * b + 1) (j + 1) t * endVal (2 * b + 1) j t
        / normSqT (2 * b + 1) j t := by
  have h3 := normSqT_pos (2 * b + 1) ht (j + 1)
  have h4 := normSqT_pos (2 * b + 1) ht j
  have h5 := Real.sqrt_pos.2 h3
  have h6 : √t * √t = t := Real.mul_self_sqrt ht.le
  rw [topVal, compVal, laguerreWeight_eq]
  field_simp
  rw [Real.sq_sqrt ht.le]
  ring

private lemma topVal_sq {t : ℝ} (ht : 0 < t) (j : ℕ) : topVal b j t ^ 2
    = laguerreWeight (2 * b + 1) t * endVal (2 * b + 1) (j + 1) t ^ 2
        / normSqT (2 * b + 1) (j + 1) t := by
  have h3 := normSqT_pos (2 * b + 1) ht (j + 1)
  rw [topVal, div_pow, mul_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt h3.le, laguerreWeight_eq]

-- The algebraic relation for the recurrence coefficient.
private lemma normSqT_ratio' {t : ℝ} (ht : 0 < t) (j : ℕ) :
    normSqT (2 * b + 1) (j + 1) t / normSqT (2 * b + 1) j t = (j + 1) * (j + 2 * b + 2)
      - t * endDensity (2 * b + 1) (j + 1) t - t * (topVal b j t * compVal b j t) := by
  rw [normSqT_ratio (2 * b + 1) ht, topVal_mul_compVal ht]
  push_cast; ring

/-- For `t > 0`, the functions `Q = topVal b j` and `P = compVal b j` satisfy
`t Q'(t) = (j + b + 3/2 - t/2) Q(t) + P(t) - t Q(t)³ / 2`. -/
lemma hasDerivAt_topVal {t : ℝ} (ht : 0 < t) (j : ℕ) : HasDerivAt (topVal b j)
    (((j + b + 3 / 2 - t / 2) * topVal b j t + compVal b j t - t * topVal b j t ^ 3 / 2)
        / t) t := by
  have h3 := normSqT_pos (2 * b + 1) ht (j + 1)
  have h4 := normSqT_pos (2 * b + 1) ht j
  have h5 := Real.sqrt_pos.2 h3
  have h6 := Real.sqrt_pos.2 ht
  have hs := (hasDerivAt_id t).sqrt ht.ne'
  have hhs := (hasDerivAt_normSqT (2 * b + 1) ht (j + 1)).sqrt h3.ne'
  have h1 := ((hs.fun_mul (hasDerivAt_halfWeight b ht)).fun_mul
      (hasDerivAt_endVal (2 * b + 1) ht j)).fun_div
    hhs h5.ne'
  refine h1.congr_deriv ?_
  have e1 : √t ^ 2 = t := Real.sq_sqrt ht.le
  have e2 : √(normSqT (2 * b + 1) (j + 1) t) ^ 2 = normSqT (2 * b + 1) (j + 1) t :=
      Real.sq_sqrt h3.le
  have e3 : topVal b j t ^ 3 = topVal b j t * topVal b j t ^ 2 := by ring
  rw [e3, topVal_sq ht, topVal, compVal, endVal_def, laguerreWeight_eq]
  simp only [id]
  set r := √t
  set g := √(normSqT (2 * b + 1) (j + 1) t)
  rw [← e2, ← e1]
  field_simp
  ring

/-- For `t > 0`, the functions `Q = topVal b j`, `P = compVal b j` and
`ρ = endDensity (2 * b + 1) (j + 1)` satisfy
`t P'(t) = (t/2 - κ) P(t) - (j + 1)(j + 2b + 2) Q(t) + t ρ(t) Q(t) + (3/2) t Q(t)² P(t)`, where
`κ = j + b + 3/2`. -/
lemma hasDerivAt_compVal {t : ℝ} (ht : 0 < t) (j : ℕ) : HasDerivAt (compVal b j)
    (((t / 2 - (j + b + 3 / 2)) * compVal b j t - (j + 1) * (j + 2 * b + 2) * topVal b j t
      + t * endDensity (2 * b + 1) (j + 1) t * topVal b j t
          + 3 / 2 * t * topVal b j t ^ 2 * compVal b j t) / t) t := by
  have h3 := normSqT_pos (2 * b + 1) ht (j + 1)
  have h4 := normSqT_pos (2 * b + 1) ht j
  have h5 := Real.sqrt_pos.2 h3
  have h6 := Real.sqrt_pos.2 ht
  have hs := (hasDerivAt_id t).sqrt ht.ne'
  have hhs := (hasDerivAt_normSqT (2 * b + 1) ht (j + 1)).sqrt h3.ne'
  have h1 := (((hs.fun_mul (hasDerivAt_halfWeight b ht)).fun_mul hhs).fun_mul
    (hasDerivAt_endVal' (2 * b + 1) ht j)).fun_div (hasDerivAt_normSqT (2 * b + 1) ht j) h4.ne'
  refine h1.congr_deriv ?_
  have e1 : √t ^ 2 = t := Real.sq_sqrt ht.le
  have e2 : √(normSqT (2 * b + 1) (j + 1) t) ^ 2 = normSqT (2 * b + 1) (j + 1) t :=
      Real.sq_sqrt h3.le
  have e4 := normSqT_ratio' (b := b) ht j
  have e5 : t * endDensity (2 * b + 1) (j + 1) t * topVal b j t = ((j + 1) * (j + 2 * b + 2)
      - normSqT (2 * b + 1) (j + 1) t / normSqT (2 * b + 1) j t - t *
          (topVal b j t * compVal b j t)) * topVal b j t := by
    rw [e4]; ring
  rw [e5, topVal, compVal, diagCoeff_eq (2 * b + 1) ht, endVal_def, endVal_def, laguerreWeight_eq]
  simp only [id]
  push_cast
  clear hs hhs h1 e4 e5
  generalize endVal (2 * b + 1) (j + 1) t = E at *
  generalize endVal (2 * b + 1) j t = E' at *
  generalize normSqT (2 * b + 1) j t = H' at *
  generalize normSqT (2 * b + 1) (j + 1) t = H at *
  generalize halfWeight b t = W at *
  generalize √t = r at *
  generalize √H = g at *
  subst e1 e2
  field_simp
  ring

/-- For `t > 0`, the function `t ↦ t ρ(t)`, where `ρ = endDensity (2 * b + 1) (j + 1)`, has at `t`
the derivative `-Q(t) P(t)`, where `Q = topVal b j` and `P = compVal b j`. -/
lemma hasDerivAt_t_mul_endDensity {t : ℝ} (ht : 0 < t) (j : ℕ) :
    HasDerivAt (fun t => t * endDensity (2 * b + 1) (j + 1) t)
        (-(topVal b j t * compVal b j t)) t := by
  have h3 := normSqT_pos (2 * b + 1) ht (j + 1)
  have h4 := normSqT_pos (2 * b + 1) ht j
  have h1 : (fun t => t * endDensity (2 * b + 1) (j + 1) t) =ᶠ[𝓝 t] fun t => (j + 1) *
      (j + 2 * b + 2)
      - normSqT (2 * b + 1) (j + 1) t / normSqT (2 * b + 1) j t
          - t * (topVal b j t * compVal b j t) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [normSqT_ratio' hs]; ring
  have h2 := (((hasDerivAt_normSqT (2 * b + 1) ht (j + 1)).fun_div
    (hasDerivAt_normSqT (2 * b + 1) ht j) h4.ne').const_sub
      ((j + 1) * (j + 2 * b + 2) : ℝ)).fun_sub ((hasDerivAt_id t).fun_mul
        ((hasDerivAt_topVal (b := b) ht j).fun_mul (hasDerivAt_compVal (b := b) ht j)))
  refine (h2.congr_of_eventuallyEq h1).congr_deriv ?_
  have h5 := Real.sqrt_pos.2 h3
  have h6 := Real.sqrt_pos.2 ht
  have e1 : √t ^ 2 = t := Real.sq_sqrt ht.le
  have e2 : √(normSqT (2 * b + 1) (j + 1) t) ^ 2 = normSqT (2 * b + 1) (j + 1) t :=
      Real.sq_sqrt h3.le
  have e4 := normSqT_ratio' (b := b) ht j
  have e5 : t * endDensity (2 * b + 1) (j + 1) t = (j + 1) * (j + 2 * b + 2)
      - normSqT (2 * b + 1) (j + 1) t / normSqT (2 * b + 1) j t
          - t * (topVal b j t * compVal b j t) := by
    rw [e4]; ring
  rw [e5, topVal, compVal, endVal_def, endVal_def, laguerreWeight_eq]
  simp only [id]
  clear h1 h2 e4 e5
  generalize endVal (2 * b + 1) (j + 1) t = E at *
  generalize endVal (2 * b + 1) j t = E' at *
  generalize normSqT (2 * b + 1) j t = H' at *
  generalize normSqT (2 * b + 1) (j + 1) t = H at *
  generalize halfWeight b t = W at *
  generalize √t = r at *
  generalize √H = g at *
  subst e1 e2
  field_simp
  ring

/-- For odd `j + 1` and `t > 0`, the functions `C = edgeCoeff b j`, `Q = topVal b j` and
`P = compVal b j` satisfy `C'(t) = (P(t) - Q(t) C(t)²) / (2 √t) + Q(t)² C(t) / 2`. -/
lemma hasDerivAt_edgeCoeff {j : ℕ} (hj : Odd (j + 1)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (edgeCoeff b j)
    ((compVal b j t - topVal b j t * edgeCoeff b j t ^ 2) / (2 * √t)
        + topVal b j t ^ 2 * edgeCoeff b j t / 2) t := by
  have h3 := normSqT_pos (2 * b + 1) ht (j + 1)
  have h4 := normSqT_pos (2 * b + 1) ht j
  have h5 := Real.sqrt_pos.2 h3
  have h6 := Real.sqrt_pos.2 ht
  have hhs := (hasDerivAt_normSqT (2 * b + 1) ht (j + 1)).sqrt h3.ne'
  have h1 := (hasDerivAt_leadCoeff b hj ht).fun_mul hhs
  refine h1.congr_deriv ?_
  have e1 : √t ^ 2 = t := Real.sq_sqrt ht.le
  have e2 : √(normSqT (2 * b + 1) (j + 1) t) ^ 2 = normSqT (2 * b + 1) (j + 1) t :=
      Real.sq_sqrt h3.le
  rw [edgeCoeff, topVal, compVal, endVal_def, laguerreWeight_eq]
  clear hhs h1
  generalize leadCoeff b (j + 1) t = c at *
  generalize endVal (2 * b + 1) (j + 1) t = E at *
  generalize endVal (2 * b + 1) j t = E' at *
  generalize normSqT (2 * b + 1) j t = H' at *
  generalize normSqT (2 * b + 1) (j + 1) t = H at *
  generalize halfWeight b t = W at *
  generalize √t = r at *
  generalize √H = g at *
  subst e1 e2
  field_simp

/-- For `t > 0`, `twiceLogDeriv b (j + 1) t = ρ(t) + C(t) Q(t) / √t`, where
`ρ = endDensity (2 * b + 1) (j + 1)`, `C = edgeCoeff b j` and `Q = topVal b j`. -/
lemma twiceLogDeriv_eq {t : ℝ} (ht : 0 < t) (j : ℕ) :
    twiceLogDeriv b (j + 1) t = endDensity (2 * b + 1) (j + 1) t + edgeCoeff b j t * topVal b j t /
        √t := by
  have h3 := normSqT_pos (2 * b + 1) ht (j + 1)
  have h5 := Real.sqrt_pos.2 h3
  have h6 := Real.sqrt_pos.2 ht
  rw [twiceLogDeriv, edgeCoeff, topVal]
  field_simp

/-- The number `(j + 1)! (j + 2b + 2)!`, the limit of `normSqT (2 * b + 1) (j + 1) t` as `t → ∞`. -/
def normSqLim (b j : ℕ) : ℝ := ((j + 1).factorial : ℝ) * ((j + 1 + (2 * b + 1)).factorial : ℝ)

/-- The number `normSqLim b j = (j + 1)! (j + 2b + 2)!` is positive. -/
lemma normSqLim_pos (b j : ℕ) : 0 < normSqLim b j := by unfold normSqLim; positivity

/-- The function `Q = topVal b j` satisfies `log Q(t) - (j + b + 3/2) log t + t/2 → -(1/2) log H` as
`t → ∞`, where `H = normSqLim b j`. -/
lemma tendsto_log_topVal (b j : ℕ) : Tendsto (fun t => Real.log (topVal b j t)
    - (j + b + 3 / 2) * Real.log t + t / 2) atTop (𝓝 (-(1 / 2) * Real.log (normSqLim b j))) := by
  have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp
    (tendsto_endVal_div_pow (2 * b + 1) (j + 1))
  have h2 := ((Real.continuousAt_log (normSqLim_pos b j).ne').tendsto.comp
    (tendsto_normSqT (2 * b + 1) (j + 1))).const_mul (1 / 2 : ℝ)
  have h3 := h1.sub h2
  rw [Real.log_one, zero_sub, ← neg_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have e1 := endVal_pos (2 * b + 1) ht (j + 1)
  have e2 := normSqT_pos (2 * b + 1) ht (j + 1)
  have e3 := Real.sqrt_pos.2 ht
  have e4 := Real.sqrt_pos.2 e2
  simp only [Function.comp]
  rw [topVal, halfWeight_apply, Real.log_div (by positivity) e4.ne',
      Real.log_mul (by positivity) e1.ne',
    Real.log_mul e3.ne' (by positivity), Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow, Real.log_sqrt ht.le, Real.log_sqrt e2.le,
    Real.log_div e1.ne' (by positivity), Real.log_pow]
  push_cast; ring

/-- For odd `j + 1`, `edgeCoeff b j t → √H L_j / (2 j! (j + 2b + 1)!)` as `t → ∞`, where
`H = normSqLim b j` and `L_j = halfMomentLim b j`. -/
lemma tendsto_edgeCoeff {j : ℕ} (hj : Odd (j + 1)) : Tendsto (edgeCoeff b j) atTop
    (𝓝 (√(normSqLim b j) * halfMomentLim b j /
        (2 * ((j.factorial : ℝ) * ((j + (2 * b + 1)).factorial : ℝ))))) := by
  obtain ⟨h1, -, -, h4⟩ := tendsto_halfMoment_theta b j
  have h5 := tendsto_normSqT (2 * b + 1) j
  have h6 := (Real.continuous_sqrt.tendsto _).comp (tendsto_normSqT (2 * b + 1) (j + 1))
  have h7 : Tendsto (fun t => theta b (j + 1) t + 1) atTop (𝓝 2) := by
    have := h4.add_const 1; norm_num at this; exact this
  have h8 := (h6.mul h1).div (h7.mul h5) (by positivity)
  refine h8.congr' ?_
  filter_upwards [eventually_gt_atTop 0, h4.eventually (lt_mem_nhds zero_lt_one)] with t ht hth
  have e1 := halfMoment_neg b hj ht
  have e2 := normSqT_pos (2 * b + 1) ht j
  have e3 := theta_sq b ht j
  have e4 : theta b (j + 1) t + 1 ≠ 0 := by linarith
  simp only [Pi.div_apply, Function.comp]
  rw [edgeCoeff, leadCoeff, div_eq_iff (mul_ne_zero e4 e2.ne')]
  have e5 : halfMoment b (j + 1) t * halfMoment b j t
      = (theta b (j + 1) t ^ 2 - 1) * normSqT (2 * b + 1) j t := by
    rw [e3]; field_simp; ring
  have e6 : halfMoment b j t
      = (theta b (j + 1) t ^ 2 - 1) * normSqT (2 * b + 1) j t / halfMoment b (j + 1) t := by
    rw [← e5, mul_div_cancel_left₀ _ e1.ne]
  rw [e6]
  field_simp
  ring

end

end MathlibExt.Probability.TracyWidom
