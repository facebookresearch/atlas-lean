/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import MathlibExt.NumberTheory.CatalanOddMultipleHarmonicDivTsum
public import MathlibExt.NumberTheory.CentralBinomialBetaPartialFractions
public import MathlibExt.NumberTheory.HyperharmonicEulerCentralBinomial
public import MathlibExt.NumberTheory.HyperharmonicEulerSums
public import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddHarmonicSubDivChooseHalfSqTsum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddMultipleHarmonicQuarterMulMemPiMul

/-!
# Weighted odd harmonic central binomial sums at one quarter

`MetaMathlibExt.choose_centralBinom_oddMultipleHarmonic_quarter_sum_mem` proves convergence and
expresses the sum as the lemniscate constant times an element of the beta period algebra.
The unweighted sum follows from the product of the two quarter-shift sums and a beta integral.
The binomial weights are handled by induction.

Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 10, first statement.
-/

namespace MetaMathlibExt

@[expose] public section

open Real

local notation "ϖ" => (2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 4))⁻¹)

private lemma lemniscate_eq_half_realBeta : ϖ = realBeta (1 / 4) (1 / 2) / 2 := by
  let f (t : ℝ) := (Real.sqrt (1 - t ^ 4))⁻¹
  let g (u : ℝ) := u ^ ((1 / 4 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun u : ℝ => u ^ (1 / 4 : ℝ))
    (f' := fun u : ℝ => (1 / 4 : ℝ) * u ^ ((1 / 4 : ℝ) - 1))
    (g := f) (a := 0) (b := 1)
    (Real.continuous_rpow_const (by norm_num)).continuousOn
    (fun u hu => by
      have hu₀ : 0 < u := by simpa using hu.1
      exact Real.hasDerivAt_rpow_const (Or.inl hu₀.ne'))
    (fun u hu => by
      have hu₀ : 0 < u := by simpa using hu.1
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg hu₀.le _))
  have hpow (u : ℝ) (hu : 0 ≤ u) : (u ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num
  have hchange : (∫ t in (0 : ℝ)..1, f t) = (1 / 4) * ∫ u in (0 : ℝ)..1, g u := by
    rw [← intervalIntegral.integral_const_mul]
    rw [Real.zero_rpow (by norm_num), Real.one_rpow] at hsub
    rw [← hsub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    simp only [Function.comp_apply, f, g, hpow u hu.1.le]
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num,
      Real.rpow_neg (sub_nonneg.mpr hu.2)]
    ring
  have hbeta : (∫ u in (0 : ℝ)..1, g u) = realBeta (1 / 4) (1 / 2) := by
    apply Complex.ofReal_injective
    calc
      _ = Complex.betaIntegral (1 / 4) (1 / 2) := by
        rw [← intervalIntegral.integral_ofReal, Complex.betaIntegral]
        apply intervalIntegral.integral_congr_ae
        filter_upwards with u hu
        rw [Set.uIoc_of_le zero_le_one] at hu
        dsimp only [g]
        rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.1.le,
          Complex.ofReal_cpow (sub_nonneg.mpr hu.2)]
        push_cast
        ring_nf
      _ = _ := by
        rw [realBeta, Complex.ofReal_div, Complex.ofReal_mul,
          ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
        push_cast
        exact Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num)
  change 2 * (∫ t in (0 : ℝ)..1, f t) = _
  rw [hchange, hbeta]
  ring

private lemma lemniscate_mul_complementary_beta : ϖ * realBeta (3 / 4) (1 / 2) = 2 * π := by
  rw [lemniscate_eq_half_realBeta]
  have hquarter : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hthree : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  simp only [realBeta, show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num,
    show (3 / 4 : ℝ) + 1 / 2 = 1 / 4 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 4 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  field_simp
  linear_combination 4 * Real.sq_sqrt Real.pi_pos.le

private noncomputable def quarterSummand (k p m n : ℕ) : ℝ :=
  (n.choose m : ℝ) * ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
    (4 ^ n * ((n : ℝ) + 1 / 4) ^ p)

private lemma quarter_hasSum (k p : ℕ) (hp : 0 < p) :
    ∃ x ∈ eulerSumBetaPeriodAlgebra,
      HasSum (fun n => (quarterSummand k p 0 n : ℂ)) ((ϖ : ℂ) * x) := by
  obtain ⟨hs, _, x, hx, hprod⟩ :=
    centralBinom_oddMultipleHarmonic_quarter_mul_mem_pi_mul k 0 p 1 hp Nat.one_pos
  have hcomp := (multichoose_beta_hasSum (1 / 2) (3 / 4)
    (by norm_num) (by norm_num) (by norm_num)).tsum_eq
  simp only [multichoose_half, div_div, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomp
  simp only [oddMultipleHarmonic_zero, mul_one, pow_one, hcomp] at hprod
  have hscale := congrArg Complex.ofReal lemniscate_mul_complementary_beta
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hscale
  have hne : (realBeta (3 / 4) (1 / 2) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold realBeta
    exact (div_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num))) (Real.Gamma_pos_of_pos (by norm_num))).ne'
  have hhalf : (1 / 2 : ℂ) ∈ eulerSumBetaPeriodAlgebra := by
    simpa using eulerSumBetaPeriodAlgebra.algebraMap_mem (1 / 2 : ℚ)
  refine ⟨x * (1 / 2), mul_mem hx hhalf, ?_⟩
  have h := Complex.hasSum_ofReal.mpr hs.hasSum
  simp only [quarterSummand, Nat.choose_zero_right, Nat.cast_one, one_mul]
  convert h using 1
  apply mul_right_cancel₀ hne
  linear_combination (x * (1 / 2)) * hscale - hprod

private lemma weighted_quarter_hasSum (k m p : ℕ) (hmp : m < p) :
    ∃ x ∈ eulerSumBetaPeriodAlgebra,
      HasSum (fun n => (quarterSummand k p m n : ℂ)) ((ϖ : ℂ) * x) := by
  induction m generalizing p with
  | zero => exact quarter_hasSum k p hmp
  | succ m ih =>
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    obtain ⟨x, hx, hxs⟩ := ih p (by omega)
    obtain ⟨y, hy, hys⟩ := ih (p + 1) (by omega)
    have hq (q : ℚ) : (q : ℂ) ∈ eulerSumBetaPeriodAlgebra :=
      eulerSumBetaPeriodAlgebra.algebraMap_mem q
    have hshift : (m + 1 / 4 : ℂ) ∈ eulerSumBetaPeriodAlgebra := by
      simpa using hq (m + 1 / 4)
    have hinv : (m + 1 : ℂ)⁻¹ ∈ eulerSumBetaPeriodAlgebra := by
      simpa using hq (m + 1)⁻¹
    refine ⟨(x - (m + 1 / 4 : ℂ) * y) * (m + 1 : ℂ)⁻¹,
      mul_mem (sub_mem hx (mul_mem hshift hy)) hinv, ?_⟩
    have hs := (hxs.sub (hys.mul_left (m + 1 / 4 : ℂ))).div_const (m + 1 : ℂ)
    rw [show ((ϖ : ℂ) * x - (m + 1 / 4 : ℂ) * ((ϖ : ℂ) * y)) / (m + 1 : ℂ) =
      (ϖ : ℂ) * ((x - (m + 1 / 4 : ℂ) * y) * (m + 1 : ℂ)⁻¹) by ring] at hs
    refine hs.congr_fun fun n => ?_
    have hchoose : (m + 1 : ℝ) * n.choose (m + 1) = ((n : ℝ) - m) * n.choose m := by
      by_cases h : m ≤ n
      · simpa [Nat.cast_sub h, mul_comm] using
          congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n m)
      · rw [Nat.choose_eq_zero_of_lt (by omega : n < m + 1),
          Nat.choose_eq_zero_of_lt (by omega : n < m)]
        simp
    have hterm : quarterSummand k (p + 1) (m + 1) n =
        (quarterSummand k p m n - (m + 1 / 4 : ℝ) * quarterSummand k (p + 1) m n) /
          (m + 1 : ℝ) := by
      unfold quarterSummand
      have hn : (n : ℝ) + 1 / 4 ≠ 0 := by positivity
      rw [pow_succ]
      field_simp
      linear_combination 4 * ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n * hchoose
    simpa only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]
      using congrArg Complex.ofReal hterm

/-- **Odd harmonic central binomial sums with weight $\binom{n}{m}$ at shift $1/4$.** Let
$k, m \ge 0$ and $p > m$ be integers, let $O_n(k)$ denote the depth-$k$ odd harmonic number, let
$\beta$ be the Dirichlet beta function, and let
$$\varpi = 2 \int_0^1 \frac{dt}{\sqrt{1 - t^4}}$$
be the lemniscate constant. Then the series of real numbers
$$\sum_{n \ge 0} \binom{n}{m} \frac{\binom{2n}{n} O_n(k)}{4^n (n + 1/4)^p}$$
converges, and its sum equals $\varpi x$ for some $x$ in the algebra
$\mathbb{Q}[\log 2, \pi, \zeta(2j+1)_{j \ge 1}, \beta(2j)_{j \ge 1}] \subseteq \mathbb{C}$. The
terms with $n < k$ are $0$, since $O_n(k) = 0$ for $n < k$, so this is also the sum over $n \ge k$.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 10, first statement (`integers-2026-A81-cor-10`). -/
public theorem choose_centralBinom_oddMultipleHarmonic_quarter_sum_mem
    (k p m : ℕ) (hmp : m < p) :
    Summable (fun n : ℕ => (n.choose m : ℝ) * ((2 * n).choose n : ℝ) *
        oddMultipleHarmonic k n / (4 ^ n * ((n : ℝ) + 1 / 4) ^ p)) ∧
      ∃ x ∈ eulerSumBetaPeriodAlgebra,
        ((∑' n : ℕ, (n.choose m : ℝ) * ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
          (4 ^ n * ((n : ℝ) + 1 / 4) ^ p) : ℝ) : ℂ) =
          (((2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 4))⁻¹) : ℝ) : ℂ) * x
    := by
  obtain ⟨x, hx, hs⟩ := weighted_quarter_hasSum k m p hmp
  refine ⟨Complex.summable_ofReal.mp hs.summable, x, hx, ?_⟩
  rw [Complex.ofReal_tsum]
  simpa only [quarterSummand, Complex.ofReal_mul, Complex.ofReal_ofNat] using hs.tsum_eq

end

end MetaMathlibExt
