/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.Residue
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The polynomial in the residue at a pole

Cauchy's formula reduces the residue to a derivative of `H(z) z^(-n-1)`. Differentiating
once replaces `H` by `H'` in one term and by `H(z) / z` in the other. Only the latter term
picks up the factor `-(n+1)`, so it alone contributes to the highest power of `n`.
-/

open Filter Metric Polynomial Topology
open scoped Real

namespace Complex

/-- Suppose `a ≠ 0`, `m ≥ 1` and `F(z) = (z - a)⁻ᵐ H(z)` near but not at `a`, with `H`
analytic and nonzero at `a`. The residue of `F(z) z^(-n-1)` at `a` is `a⁻ⁿ P(n)` for all
natural `n`, where `P` has degree `m - 1` and leading coefficient
`(-1)^(m-1) H(a) / (a^m (m-1)!)`.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§3.2, Def. 3.5, eq. (3.7) and Lemma 3.6, pp. 80–81) (not read; unverified)][pemantle2024acsv]. -/
public theorem exists_residue_polynomial_of_pole {a : ℂ} {m : ℕ} {F H : ℂ → ℂ}
    (ha : a ≠ 0) (hm : 1 ≤ m) (hH : AnalyticAt ℂ H a) (hne : H a ≠ 0)
    (hF : ∀ᶠ z in 𝓝[≠] a, F z = ((z - a) ^ m)⁻¹ * H z) :
    ∃ P : ℂ[X], P.natDegree = m - 1 ∧
      P.leadingCoeff = (-1) ^ (m - 1) * H a / (a ^ m * (m - 1).factorial) ∧
      ∀ n : ℕ, residue (fun z ↦ F z * (z ^ (n + 1))⁻¹) a = (a ^ n)⁻¹ * P.eval (n : ℂ) := by
  have hw (n : ℕ) : AnalyticAt ℂ (fun z : ℂ ↦ (z ^ (n + 1))⁻¹) a :=
    (analyticAt_id.fun_pow _).fun_inv (pow_ne_zero _ ha)
  -- Allow a vanishing numerator in the induction, tracking the top coefficient instead.
  have poly (k : ℕ) (G : ℂ → ℂ) (hG : AnalyticAt ℂ G a) :
      ∃ P : ℂ[X], P.natDegree ≤ k ∧ P.coeff k = (-1) ^ k * G a / a ^ (k + 1) ∧
        ∀ n : ℕ, iteratedDeriv k (fun z ↦ G z * (z ^ (n + 1))⁻¹) a =
          (a ^ n)⁻¹ * P.eval (n : ℂ) := by
    induction k generalizing G with
    | zero =>
      refine ⟨C (G a / a), by simp, by simp, fun n ↦ ?_⟩
      simp only [iteratedDeriv_zero, eval_C, pow_succ, mul_inv, div_eq_mul_inv]
      ring
    | succ k ih =>
      have hD : AnalyticAt ℂ (fun z ↦ G z / z) a := hG.fun_div analyticAt_id ha
      obtain ⟨P, hp, _, hP⟩ := ih _ hG.deriv
      obtain ⟨Q, hq, hc, hQ⟩ := ih _ hD
      refine ⟨P - Q - X * Q, ?_, ?_, fun n ↦ ?_⟩
      · have hpq := (natDegree_sub_le P Q).trans (max_le hp hq)
        refine (natDegree_sub_le _ _).trans (max_le (hpq.trans k.le_succ) ?_)
        apply natDegree_mul_le.trans
        rw [natDegree_X, add_comm]
        exact Nat.add_le_add_right hq 1
      · rw [coeff_sub, coeff_sub, coeff_eq_zero_of_natDegree_lt (hp.trans_lt k.lt_succ_self),
          coeff_eq_zero_of_natDegree_lt (hq.trans_lt k.lt_succ_self), coeff_X_mul, hc,
          pow_succ (-1), pow_succ a (k + 1)]
        ring
      · have hd : deriv (fun z ↦ G z * (z ^ (n + 1))⁻¹) =ᶠ[𝓝 a]
            fun z ↦ deriv G z * (z ^ (n + 1))⁻¹ -
              ((n : ℂ) + 1) * (G z / z * (z ^ (n + 1))⁻¹) := by
          filter_upwards [hG.eventually_analyticAt, eventually_ne_nhds ha] with z hz hz0
          rw [(hz.differentiableAt.hasDerivAt.fun_mul
            ((hasDerivAt_pow (n + 1) z).fun_inv (pow_ne_zero _ hz0))).deriv]
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
          field_simp
          ring
        rw [iteratedDeriv_succ', hd.iteratedDeriv_eq k,
          iteratedDeriv_fun_sub (hG.deriv.fun_mul (hw n)).contDiffAt
            (analyticAt_const.fun_mul (hD.fun_mul (hw n))).contDiffAt,
          iteratedDeriv_const_mul_field, hP, hQ, eval_sub, eval_sub, eval_mul, eval_X]
        ring
  obtain _ | k := m
  · exact absurd hm (by decide)
  rw [Nat.add_sub_cancel]
  obtain ⟨Q, hq, hc, hQ⟩ := poly k H hH
  let P := C (k.factorial : ℂ)⁻¹ * Q
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have htop : P.coeff k = (-1) ^ k * H a / (a ^ (k + 1) * k.factorial) := by
    simp only [P, coeff_C_mul, hc]
    ring
  have hdeg : P.natDegree = k := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_C_mul_le _ _).trans hq) ?_
    rw [htop]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) hne)
      (mul_ne_zero (pow_ne_zero _ ha) hfac)
  refine ⟨P, hdeg, by rw [leadingCoeff, hdeg, htop], fun n ↦ ?_⟩
  -- On every sufficiently small circle the defining integral is a Cauchy integral.
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((hH.fun_mul (hw n)).eventually_analyticAt.and (eventually_nhdsWithin_iff.mp hF))
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hsub : closedBall a r ⊆ closedBall a R := closedBall_subset_closedBall hr.2.le
  have hd : DifferentiableOn ℂ (fun z ↦ H z * (z ^ (n + 1))⁻¹) (closedBall a r) :=
    fun _ hz ↦ (hball (hsub hz)).1.differentiableAt.differentiableWithinAt
  have heq : (∮ z in C(a, r), F z * (z ^ (n + 1))⁻¹) =
      ∮ z in C(a, r), (1 / (z - a) ^ (k + 1)) • (H z * (z ^ (n + 1))⁻¹) := by
    refine circleIntegral.integral_congr hr.1.le fun z hz ↦ ?_
    rw [(hball (hsub (sphere_subset_closedBall hz))).2 (ne_of_mem_sphere hz hr.1.ne'),
      one_div, smul_eq_mul, mul_assoc]
  rw [heq, hd.circleIntegral_one_div_sub_center_pow_smul hr.1 k, hQ, smul_eq_mul,
    smul_eq_mul, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel_left₀ two_pi_I_ne_zero]
  simp only [P, eval_mul, eval_C]
  ring

end Complex
