/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FunctionalAnalysis.VolterraOperator
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact norms for positive series in the Volterra operator

For integration from zero on the unit interval, evaluation at one on the constant unit input
attains the factorial bound for every power simultaneously. This also computes the norm of
positive series of powers, including the solution operator for the linear Picard equation.
-/

public section

open Set
open scoped Ring

namespace MathlibExt.Analysis.FunctionalAnalysis.VolterraOperator

local notation "V" => volterraOperator
local notation "Op" => VolterraSpace →L[ℝ] VolterraSpace

/-- **Repeated integration of the constant one attains the pointwise factorial bound.**
For the real Volterra operator $V$ on continuous functions on $[0,1]$, every integer $n\ge0$
and every $x\in[0,1]$ satisfy $(V^n1)(x)=x^n/n!$.

Source: proved here. Jiří Lebl, *Basic Analysis I*, v6.3, §6.3, Example 6.3.3, p. 250,
https://www.jirka.org/ra/, computes the first Picard approximations for $y'=y$, $y(0)=1$.
The formula here is for the individual iterated integrals at every order. -/
theorem volterra_pow_one_apply (n : ℕ) (x : Icc (0 : ℝ) 1) :
    ((V ^ n) (1 : VolterraSpace)) x = (x : ℝ) ^ n / n.factorial := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have he : (V ^ (n + 1)) (1 : VolterraSpace) = V ((V ^ n) 1) := by rw [pow_succ']; rfl
    rw [he, volterraOperator_apply]
    calc
      _ = ∫ t in (0 : ℝ)..(x : ℝ), t ^ n / n.factorial := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le x.property.1]
        intro t ht
        have h : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans x.property.2⟩
        rw [volterraExtend_apply_of_mem h]; exact ih ⟨t, h⟩
      _ = _ := by
        rw [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
        push_cast; simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, div_div, mul_comm]

private noncomputable def endEval : Op →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ (⟨1, by simp⟩ : Icc (0 : ℝ) 1)).comp
    (ContinuousLinearMap.apply ℝ VolterraSpace (1 : VolterraSpace))

private lemma endEval_pow (n : ℕ) : endEval (V ^ n) = 1 / n.factorial := by
  simpa [endEval] using volterra_pow_one_apply n (⟨1, by simp⟩ : Icc (0 : ℝ) 1)

private lemma norm_endEval_le (T : Op) : ‖endEval T‖ ≤ ‖T‖ := by
  calc
    _ ≤ ‖T (1 : VolterraSpace)‖ := (T 1).norm_coe_le_norm _
    _ ≤ ‖T‖ := by simpa using T.le_opNorm (1 : VolterraSpace)

/-- **Volterra powers have operator norm equal to the reciprocal factorial.**
For integration from zero on real continuous functions on $[0,1]$ with the supremum norm,
$\|V^n\|=1/n!$ for every nonnegative integer $n$.

Source: proved here using the existing bound `norm_volterraOperator_pow_le` and the constant
unit input. Related: Jiří Lebl, *Basic Analysis I*, v6.3, §6.3, Example 6.3.3, p. 250,
https://www.jirka.org/ra/, on exponential Picard approximations. -/
theorem norm_volterra_pow_eq (n : ℕ) : ‖V ^ n‖ = 1 / (n.factorial : ℝ) := by
  refine le_antisymm (norm_volterraOperator_pow_le n) ?_
  simpa [endEval_pow, Real.norm_eq_abs, abs_of_nonneg] using norm_endEval_le (V ^ n)

private lemma factorial_series_norms {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (T : A) (hT : ∀ n : ℕ, ‖T ^ n‖ = 1 / (n.factorial : ℝ)) (c : ℕ → ℝ) (n : ℕ) :
    ‖c n • T ^ n‖ = |c n / (n.factorial : ℝ)| := by
  rw [norm_smul, hT, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (Nat.cast_nonneg n.factorial : (0 : ℝ) ≤ n.factorial), mul_one_div]

private lemma factorial_series_summable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (T : A) (hT : ∀ n : ℕ, ‖T ^ n‖ = 1 / (n.factorial : ℝ)) (c : ℕ → ℝ)
    (hs : Summable fun n ↦ c n / (n.factorial : ℝ)) : Summable fun n ↦ c n • T ^ n :=
  (hs.abs.congr (fun n ↦ (factorial_series_norms T hT c n).symm)).of_norm

/-- **Summability of a Volterra series is equivalent to factorially weighted summability.**
For any real coefficients $c_n$, the family $c_nV^n$ is summable in operator norm on the
real continuous functions on $[0,1]$ exactly when the family $c_n/n!$ is summable in $\mathbb R$.
Both sums are unordered.

Source: proved here. Compare Jiří Lebl, *Basic Analysis I*, v6.3, §6.3, Example 6.3.3, p. 250,
https://www.jirka.org/ra/. The criterion for general real coefficients is a separate result. -/
theorem summable_volterra_series_iff (c : ℕ → ℝ) :
    Summable (fun n ↦ c n • V ^ n) ↔ Summable (fun n ↦ c n / (n.factorial : ℝ)) := by
  constructor
  · intro h
    simpa [map_smul, endEval_pow, smul_eq_mul, div_eq_mul_inv] using h.mapL endEval
  · exact factorial_series_summable V norm_volterra_pow_eq c

/-- **Nonnegative coefficients give an exact norm for a convergent Volterra series.**
For $c_n\ge0$ with $\sum_n c_n/n!$ finite, the norm of $\sum_n c_n V^n$ on the real continuous
functions on the unit interval is exactly $\sum_n c_n/n!$.

Source: proved here. Related: Jiří Lebl, *Basic Analysis I*, v6.3, §6.3, Example 6.3.3,
p. 250, https://www.jirka.org/ra/. The operator norm identity is not part of the example. -/
theorem norm_tsum_volterra_of_nonneg (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hs : Summable (fun n ↦ c n / (n.factorial : ℝ))) :
    ‖∑' n, c n • V ^ n‖ = ∑' n, c n / (n.factorial : ℝ) := by
  have he (n : ℕ) : ‖c n • V ^ n‖ = c n / (n.factorial : ℝ) := by
    rw [factorial_series_norms V norm_volterra_pow_eq, abs_of_nonneg (div_nonneg (hc n)
      (Nat.cast_nonneg _))]
  apply le_antisymm
  · have bound {A : Type} [NormedRing A] (u : ℕ → A)
        (hu : ∀ n, ‖u n‖ = c n / (n.factorial : ℝ)) :
        ‖∑' n, u n‖ ≤ ∑' n, c n / (n.factorial : ℝ) := by
      simpa only [hu] using norm_tsum_le_tsum_norm (f := u) (hs.congr (fun n ↦ (hu n).symm))
    exact bound (A := Op) (fun n ↦ c n • V ^ n) he
  · have h := norm_endEval_le (∑' n, c n • V ^ n)
    rw [endEval.map_tsum ((summable_volterra_series_iff c).mpr hs)] at h
    simpa only [map_smul, endEval_pow, smul_eq_mul, mul_one_div, Real.norm_eq_abs,
      abs_of_nonneg (tsum_nonneg (fun n ↦ div_nonneg (hc n) (Nat.cast_nonneg _)))] using h

private lemma inverse_from_weighted_powers {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (a : ℝ) (T : A) (h : Summable fun n : ℕ ↦ a ^ n • T ^ n) :
    IsUnit (1 - a • T) ∧ (1 - a • T)⁻¹ʳ = ∑' n : ℕ, a ^ n • T ^ n := by
  have hs : Summable (fun n : ℕ ↦ (a • T) ^ n) := by simpa only [smul_pow] using h
  let U : Aˣ := ⟨1 - a • T, ∑' n : ℕ, (a • T) ^ n, hs.one_sub_mul_tsum_pow,
    hs.tsum_pow_mul_one_sub⟩
  refine ⟨U.isUnit, ?_⟩
  exact (show (1 - a • T)⁻¹ʳ = ∑' n : ℕ, (a • T) ^ n from Ring.inverse_unit U).trans
    (tsum_congr fun n ↦ smul_pow a T n)

/-- **The norm of the Volterra solution operator with nonnegative gain is exponential.**
On the real continuous functions on $[0,1]$, for every $a\ge0$ the operator $I-aV$ is
invertible and the norm of its inverse equals $e^a$.

Source: proved here. Jiří Lebl, *Basic Analysis I*, v6.3, §6.3, Example 6.3.3, p. 250,
https://www.jirka.org/ra/, treats the scalar initial-value problem with unit gain. The exact
operator norm for arbitrary nonnegative gain is derived here. -/
theorem isUnit_one_sub_volterra_and_norm_inverse {a : ℝ} (ha : 0 ≤ a) :
    IsUnit (1 - a • V) ∧ ‖(1 - a • V)⁻¹ʳ‖ = Real.exp a := by
  let c (n : ℕ) := a ^ n
  have hs : Summable (fun n ↦ c n / (n.factorial : ℝ)) := Real.summable_pow_div_factorial a
  have hsum := (summable_volterra_series_iff c).mpr hs
  have h := inverse_from_weighted_powers (A := Op) a V hsum
  have hexp : (∑' n, c n / (n.factorial : ℝ)) = Real.exp a := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact ⟨h.1, (congrArg norm h.2).trans ((norm_tsum_volterra_of_nonneg c (pow_nonneg ha) hs).trans
    hexp)⟩

end MathlibExt.Analysis.FunctionalAnalysis.VolterraOperator
