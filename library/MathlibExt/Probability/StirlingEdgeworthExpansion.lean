/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import MathlibExt.Combinatorics.Enumerative.StirlingAscPochhammer

/-!
# Local Edgeworth expansion for the Ewens distribution

For a compact set `L ⊆ (0, ∞)` and every order `r`, the Ewens probabilities
`p_n(k; θ) = θ ^ k s(n, k) / (θ (θ + 1) ⋯ (θ + n - 1))` have a local expansion in powers of
`(θ log n)^{-1/2}`, uniformly in `θ ∈ L` and `1 ≤ k ≤ n`.

## Main results

* `MetaMathlibExt.stirling_edgeworth_expansion`: the expansion to any order `r`. The correction
  functions `H_j` are polynomials in `x` of degree at most `3j`, with `H_0 = 1`; the statement does
  not give them in closed form.

## Proof outline

* Fourier inversion on the lattice: `p_n(k; θ) = (2π)⁻¹ ∫_{-π}^{π} φ_n(t) e^{-ikt} dt`, where
  `φ_n(t) = ∏_{i < n} (1 + θ (e^{it} - 1) / (θ + i))` is the characteristic function of the
  number of cycles.
* Mod-Poisson factorisation: `φ_n(t) = exp (λ (e^{it} - 1)) g_n(e^{it} - 1)` with
  `λ = θ log n` and `g_n(w) = n^{-θ w} ∏_{i < n} (1 + θ w / (θ + i))`. The ratios
  `g_{n+1} / g_n` are `1 + O(n⁻²)`, so `g_n` converges at rate `O(1/n)` to an analytic limit
  `G_θ`, uniformly for `0 < θ ≤ b` and `‖w‖ ≤ 3`.
* With `t = s / √λ`, `φ_n(t) e^{-iλt} = e^{-s²/2} e^{s² ρ(t)} g_n(e^{it} - 1)`, where
  `ρ(t) = (e^{it} - 1 - it + t²/2) / t²` is entire. Truncating the exponential series of
  `e^{s² ρ(t)}` and expanding each `ρ(t)^m G_θ(e^{it} - 1)` with Cauchy estimates on the unit
  circle gives a polynomial in `λ^{-1/2}`, with an error that is `O(λ^{-(r+1)/2} + 1/n)` times
  a Gaussian in `s` for `|t| ≤ 1/2`.
* For `1/2 < |t| ≤ π` the characteristic function is `O(e^{-cλ})`, and the approximant has a
  Gaussian tail beyond `|t| = 1/2`.
* The functions `H_j` are defined by Gaussian Fourier integrals of the coefficient polynomials;
  the definition uses `r` but not `L`. The Fourier integral of `s^k e^{-s²/2}` is a multiple of
  `He_k(x) e^{-x²/2}`, where `He_k` is the probabilists' Hermite polynomial of degree `k`. So
  `H_j` is a linear combination of the `He_{2m+j}` with `m ≤ r`, and the `j`-th Taylor
  coefficient of `ρ(t)^m G_θ(e^{it} - 1)` is a factor of the `m`-th term. It is `0` for `m > j`,
  since `ρ(0) = 0`. Hence `H_j` is a polynomial of degree at most `3j`, and `H_0 = G_θ(0) = 1`.

## References

* [Z. Kabluchko, A. Marynych and H. Sulzbach, *Mode and Edgeworth Expansion for the Ewens
  Distribution and the Stirling Numbers* (Theorem, lines 207–226)][kabluchko2016mode] states
  the expansion with explicit polynomials `H_j` and derives it from the authors' general
  Edgeworth expansion for profiles; the proof here is a direct Fourier-analytic argument.
-/

open Filter Finset Set
open scoped BigOperators Topology

namespace MetaMathlibExt

section StirlingEdgeworth

open Complex Metric
open scoped Real

private lemma prod_add_eq_sum_stirlingFirst (n : ℕ) (X : ℂ) :
    ∏ i ∈ range n, (X + (i : ℂ)) =
      ∑ m ∈ range (n + 1), (n.stirlingFirst m : ℂ) * X ^ m := by
  rw [Nat.sum_stirlingFirst_mul_pow]
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ih, ascPochhammer_succ_eval]

/-- The Ewens point mass `θ ^ m s(n, m) / (θ (θ + 1) ⋯ (θ + n - 1))`. -/
private noncomputable def ewensProb (θ : ℝ) (n m : ℕ) : ℝ :=
  θ ^ m * (n.stirlingFirst m : ℝ) / ∏ i ∈ range n, (θ + (i : ℝ))

/-- The product `φ_n(t) = ∏_{i < n} (1 + θ / (θ + i) (e^{it} - 1))`. For `θ > 0` it equals
`∑_m p_n(m; θ) e^{imt}` (`ewensCharFun_eq_sum`), the characteristic function of the number of
cycles of an Ewens permutation. -/
private noncomputable def ewensCharFun (θ : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ∏ i ∈ range n, (1 + ((θ / (θ + i) : ℝ) : ℂ) * (cexp (t * I) - 1))

private lemma ewensCharFun_eq_sum {θ : ℝ} (hθ : 0 < θ) (n : ℕ) (t : ℝ) :
    ewensCharFun θ n t = ∑ m ∈ range (n + 1), (ewensProb θ n m : ℂ) * cexp (m * t * I) := by
  have hD : ∀ i : ℕ, ((θ : ℂ) + i) ≠ 0 := fun i => by
    have : (0 : ℝ) < θ + i := by positivity
    exact_mod_cast this.ne'
  have h1 : ∀ i ∈ range n, (1 + ((θ / (θ + i) : ℝ) : ℂ) * (cexp (t * I) - 1)) =
      ((θ : ℂ) * cexp (t * I) + i) / ((θ : ℂ) + i) := by
    intro i _
    have hi := hD i
    rw [eq_div_iff hi]
    push_cast
    field_simp
    ring
  rw [ewensCharFun, prod_congr rfl h1, prod_div_distrib, prod_add_eq_sum_stirlingFirst, sum_div]
  refine sum_congr rfl fun m _ => ?_
  simp only [ewensProb]
  push_cast
  rw [mul_pow, ← Complex.exp_nat_mul]
  ring_nf

private lemma integral_exp_int (j : ℤ) :
    ∫ t in (-π)..π, cexp (j * t * I) = if j = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hj
  · subst hj
    simp only [Int.cast_zero, zero_mul, exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, real_smul, ofReal_add, mul_one]
    ring
  · have hc : (j : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hj) I_ne_zero
    have h1 : ∀ t : ℝ, cexp (j * t * I) = cexp ((j * I) * t) := fun t => by ring_nf
    simp_rw [h1]
    rw [integral_exp_mul_complex hc]
    have h2 : cexp (j * I * (π : ℝ)) = cexp (j * I * ((-π : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨j, by push_cast; ring⟩
    rw [h2, sub_self, zero_div]

private lemma ewensProb_eq_integral {θ : ℝ} (hθ : 0 < θ) {n k : ℕ} (hk : k ≤ n) :
    (ewensProb θ n k : ℂ) =
      (2 * π : ℂ)⁻¹ * ∫ t in (-π)..π, ewensCharFun θ n t * cexp (-(k * t * I)) := by
  have h1 : ∀ t : ℝ, ewensCharFun θ n t * cexp (-(k * t * I)) =
      ∑ m ∈ range (n + 1), (ewensProb θ n m : ℂ) * cexp (((m : ℤ) - k : ℤ) * t * I) := by
    intro t
    rw [ewensCharFun_eq_sum hθ, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_exp_int]
    rw [Finset.sum_eq_single k]
    · simp only [mul_inv_rev, sub_self, ↓reduceIte]
      field_simp
    · intro m _ hmk
      have : ((m : ℤ) - k) ≠ 0 := by omega
      simp [this]
    · intro hk'
      exact absurd (mem_range.mpr (Nat.lt_succ_of_le hk)) hk'
  · intro m _
    exact (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- The renormalised product `g_n(w) = n^{-θ w} ∏_{i < n} (1 + θ w / (θ + i))`. -/
private noncomputable def gProd (θ : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  cexp (-((θ : ℂ) * w * (Real.log n : ℂ))) * ∏ i ∈ range n, (1 + ((θ / (θ + i) : ℝ) : ℂ) * w)

private lemma ewensCharFun_eq_exp_mul (θ : ℝ) (n : ℕ) (t : ℝ) :
    ewensCharFun θ n t = cexp (((θ * Real.log n : ℝ) : ℂ) * (cexp (t * I) - 1)) *
      gProd θ n (cexp (t * I) - 1) := by
  rw [gProd, ← mul_assoc, ← Complex.exp_add]
  have : ((θ * Real.log n : ℝ) : ℂ) * (cexp (t * I) - 1) +
      -((θ : ℂ) * (cexp (t * I) - 1) * (Real.log n : ℂ)) = 0 := by push_cast; ring
  rw [this, Complex.exp_zero, one_mul, ewensCharFun]

private lemma gProd_succ (θ : ℝ) (n : ℕ) (w : ℂ) :
    gProd θ (n + 1) w = gProd θ n w * ((1 + ((θ / (θ + n) : ℝ) : ℂ) * w) *
      cexp (-((θ : ℂ) * w * ((Real.log (n + 1) - Real.log n : ℝ) : ℂ)))) := by
  simp only [gProd, prod_range_succ]
  have : cexp (-((θ : ℂ) * w * (Real.log ((n + 1 : ℕ) : ℝ) : ℂ))) =
      cexp (-((θ : ℂ) * w * (Real.log n : ℂ))) *
        cexp (-((θ : ℂ) * w * ((Real.log (n + 1) - Real.log n : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [this]
  ring

private lemma log_succ_sub_log_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) ≤ Real.log (n + 1) - Real.log n ∧
      Real.log (n + 1) - Real.log n ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.log_div (by positivity) hn'.ne']
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (x := (n + 1) / n) (by positivity)
    rw [inv_div] at h
    have h2 : 1 / ((n : ℝ) + 1) = 1 - n / (n + 1) := by field_simp; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (x := (n + 1) / n) (by positivity)
    have h2 : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    linarith

private lemma norm_gRatio_sub_one_le {b θ : ℝ} (hθ : 0 < θ) (hθb : θ ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (hnb : 6 * b ≤ n) {w : ℂ} (hw : ‖w‖ ≤ 3) :
    ‖(1 + ((θ / (θ + n) : ℝ) : ℂ) * w) *
      cexp (-((θ : ℂ) * w * ((Real.log (n + 1) - Real.log n : ℝ) : ℂ))) - 1‖ ≤
        30 * (b + 1) ^ 2 / (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hl1, hl2⟩ := log_succ_sub_log_bounds hn
  set ℓ := Real.log (n + 1) - Real.log n with hℓ
  set u := θ / (θ + n) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ θ / n := div_le_div_of_nonneg_left hθ.le hn' (by linarith)
  have hℓ0 : 0 ≤ ℓ := le_trans (by positivity) hl1
  have hdiff : |u - θ * ℓ| ≤ θ * (1 + θ) / (n : ℝ) ^ 2 := by
    rw [abs_le]
    constructor
    · have h1 : θ * ℓ ≤ θ * (1 / n) := mul_le_mul_of_nonneg_left hl2 hθ.le
      have h2 : θ * (1 / n) - θ / (θ + n) = θ ^ 2 / (n * (θ + n)) := by
        field_simp
        ring
      have h3 : θ ^ 2 / (n * (θ + n)) ≤ θ * (1 + θ) / (n : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hθ hn', mul_pos (mul_pos hθ hθ) hn']
      linarith
    · have h1 : θ * (1 / ((n : ℝ) + 1)) ≤ θ * ℓ := mul_le_mul_of_nonneg_left hl1 hθ.le
      have h2 : θ / n - θ * (1 / ((n : ℝ) + 1)) = θ / (n * (n + 1)) := by
        field_simp
        ring
      have h3 : θ / (n * (n + 1)) ≤ θ * (1 + θ) / (n : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hθ hn', mul_pos (mul_pos hθ hθ) hn', mul_pos (mul_pos hθ hn') hn',
          mul_pos (mul_pos (mul_pos hθ hθ) hn') hn']
      linarith
  set a : ℂ := (u : ℂ) * w with ha
  set β : ℂ := (θ : ℂ) * w * (ℓ : ℂ) with hβ
  have hX : 3 * θ / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn']
    linarith
  have hna : ‖a‖ ≤ 3 * θ / n := by
    rw [ha, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
    calc u * ‖w‖ ≤ θ / n * 3 := mul_le_mul hu1 hw (norm_nonneg _) (by positivity)
      _ = 3 * θ / n := by ring
  have hnβ : ‖β‖ ≤ 3 * θ / n := by
    rw [hβ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hθ.le,
      Real.norm_of_nonneg hℓ0]
    calc θ * ‖w‖ * ℓ ≤ θ * 3 * (1 / n) := by gcongr
      _ = 3 * θ / n := by ring
  have hdiffC : a - β = ((u - θ * ℓ : ℝ) : ℂ) * w := by
    rw [ha, hβ]
    push_cast
    ring
  have hkey : (1 + a) * cexp (-β) - 1 =
      (1 + a) * (cexp (-β) - 1 - (-β)) + (a - β) - a * β := by ring
  have he : ‖cexp (-β) - 1 - (-β)‖ ≤ ‖β‖ ^ 2 := by
    have := Complex.norm_exp_sub_one_sub_id_le (x := -β) (by rw [norm_neg]; linarith)
    rwa [norm_neg] at this
  have h1a : ‖1 + a‖ ≤ 3 / 2 := by
    calc ‖1 + a‖ ≤ ‖(1 : ℂ)‖ + ‖a‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by rw [norm_one]; linarith
  have hab : ‖a - β‖ ≤ 3 * (θ * (1 + θ) / (n : ℝ) ^ 2) := by
    rw [hdiffC, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |u - θ * ℓ| * ‖w‖ ≤ θ * (1 + θ) / (n : ℝ) ^ 2 * 3 :=
          mul_le_mul hdiff hw (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hmain : ‖(1 + a) * cexp (-β) - 1‖ ≤
      3 / 2 * (3 * θ / n) ^ 2 + 3 * (θ * (1 + θ) / (n : ℝ) ^ 2) + (3 * θ / n) ^ 2 := by
    rw [hkey]
    have hβ2 : ‖β‖ ^ 2 ≤ (3 * θ / n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnβ 2
    calc ‖(1 + a) * (cexp (-β) - 1 - (-β)) + (a - β) - a * β‖
        ≤ ‖(1 + a) * (cexp (-β) - 1 - (-β))‖ + ‖a - β‖ + ‖a * β‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ 3 / 2 * (3 * θ / n) ^ 2 + 3 * (θ * (1 + θ) / (n : ℝ) ^ 2) +
            (3 * θ / n) * (3 * θ / n) := by
          rw [norm_mul, norm_mul]
          gcongr
          · exact he.trans hβ2
      _ = _ := by ring
  refine hmain.trans ?_
  have hb0 : 0 < b := lt_of_lt_of_le hθ hθb
  rw [show 3 / 2 * (3 * θ / n) ^ 2 + 3 * (θ * (1 + θ) / (n : ℝ) ^ 2) + (3 * θ / n) ^ 2 =
      (51 / 2 * θ ^ 2 + 3 * θ) / (n : ℝ) ^ 2 by field_simp; ring]
  gcongr
  nlinarith

private lemma norm_gProd_le {θ : ℝ} (hθ : 0 < θ) (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 3) :
    ‖gProd θ n w‖ ≤ Real.exp (θ * 3 * Real.log n) * 4 ^ n := by
  rw [gProd, norm_mul]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hθ.le, Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
    gcongr
  · rw [norm_prod]
    calc ∏ i ∈ range n, ‖1 + ((θ / (θ + i) : ℝ) : ℂ) * w‖ ≤ ∏ _i ∈ range n, (4 : ℝ) := by
          apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
          have hq0 : 0 ≤ θ / (θ + i) := by positivity
          have hq1 : θ / (θ + i) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
          calc ‖1 + ((θ / (θ + i) : ℝ) : ℂ) * w‖
              ≤ ‖(1 : ℂ)‖ + ‖((θ / (θ + i) : ℝ) : ℂ) * w‖ := norm_add_le _ _
            _ = 1 + θ / (θ + i) * ‖w‖ := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0]
            _ ≤ 1 + 1 * 3 := by gcongr
            _ = 4 := by norm_num
      _ = 4 ^ n := by simp

private lemma gProd_bounds {b : ℝ} (hb : 0 < b) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ M C : ℝ, 0 < M ∧ 0 ≤ C ∧
      ∀ θ ∈ Ioc 0 b, ∀ w ∈ closedBall (0 : ℂ) 3, ∀ n, N₀ ≤ n →
        ‖gProd θ n w‖ ≤ M ∧ ∀ m, n ≤ m → ‖gProd θ m w - gProd θ n w‖ ≤ C / n := by
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, 6 * b + 1 ≤ N₀ := exists_nat_ge _
  have hN₁ : 1 ≤ N₀ := by exact_mod_cast (show (1 : ℝ) ≤ N₀ by linarith)
  set K : ℝ := 30 * (b + 1) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set B₀ : ℝ := Real.exp (b * 3 * Real.log N₀) * 4 ^ N₀ with hB₀
  set M : ℝ := B₀ * Real.exp (2 * K) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨N₀, hN₁, M, 2 * M * K, hM0, by positivity, ?_⟩
  intro θ hθ w hw
  obtain ⟨hθ0, hθb⟩ := hθ
  have hw' : ‖w‖ ≤ 3 := mem_closedBall_zero_iff.mp hw
  have hstep : ∀ n, N₀ ≤ n →
      ‖gProd θ (n + 1) w - gProd θ n w‖ ≤ ‖gProd θ n w‖ * (K / (n : ℝ) ^ 2) := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans hN₁ hn
    have hnb : 6 * b ≤ n := by
      have : (N₀ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [gProd_succ, ← mul_sub_one, norm_mul]
    gcongr
    exact norm_gRatio_sub_one_le hθ0 hθb hn1 hnb hw'
  have hkey : ∀ n : ℕ, 1 ≤ n → (1 + K / (n : ℝ) ^ 2) * Real.exp (2 * K / ((n : ℝ) + 1)) ≤
      Real.exp (2 * K / n) := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc (1 + K / (n : ℝ) ^ 2) * Real.exp (2 * K / ((n : ℝ) + 1))
        ≤ Real.exp (K / (n : ℝ) ^ 2) * Real.exp (2 * K / ((n : ℝ) + 1)) := by
          gcongr
          linarith [Real.add_one_le_exp (K / (n : ℝ) ^ 2)]
      _ = Real.exp (K / (n : ℝ) ^ 2 + 2 * K / ((n : ℝ) + 1)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * K / n) := by
          apply Real.exp_le_exp.mpr
          have h1 : 2 * K / (n : ℝ) - 2 * K / ((n : ℝ) + 1) - K / (n : ℝ) ^ 2 =
              K * (n - 1) / ((n : ℝ) ^ 2 * (n + 1)) := by
            field_simp
            ring
          have h2 : 0 ≤ K * (n - 1) / ((n : ℝ) ^ 2 * (n + 1)) := by
            apply div_nonneg (mul_nonneg hK0 (by linarith)) (by positivity)
          linarith
  have hbound : ∀ n, N₀ ≤ n → ‖gProd θ n w‖ * Real.exp (2 * K / n) ≤
      B₀ * Real.exp (2 * K / N₀) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      gcongr
      calc ‖gProd θ N₀ w‖ ≤ Real.exp (θ * 3 * Real.log N₀) * 4 ^ N₀ := norm_gProd_le hθ0 N₀ hw'
        _ ≤ B₀ := by
          rw [hB₀]
          gcongr
    | succ n hn ih =>
      have hn1 : 1 ≤ n := le_trans hN₁ hn
      have h1 : ‖gProd θ (n + 1) w‖ ≤ ‖gProd θ n w‖ * (1 + K / (n : ℝ) ^ 2) := by
        have := norm_le_insert' (gProd θ (n + 1) w) (gProd θ n w)
        have h2 := hstep n hn
        nlinarith [norm_sub_norm_le (gProd θ (n + 1) w) (gProd θ n w)]
      calc ‖gProd θ (n + 1) w‖ * Real.exp (2 * K / ((n + 1 : ℕ) : ℝ))
          ≤ ‖gProd θ n w‖ * (1 + K / (n : ℝ) ^ 2) * Real.exp (2 * K / ((n : ℝ) + 1)) := by
            push_cast
            gcongr
        _ = ‖gProd θ n w‖ * ((1 + K / (n : ℝ) ^ 2) * Real.exp (2 * K / ((n : ℝ) + 1))) := by ring
        _ ≤ ‖gProd θ n w‖ * Real.exp (2 * K / n) := by gcongr; exact hkey n hn1
        _ ≤ _ := ih
  have hMbound : ∀ n, N₀ ≤ n → ‖gProd θ n w‖ ≤ M := by
    intro n hn
    have h1 := hbound n hn
    have h2 : 1 ≤ Real.exp (2 * K / n) := Real.one_le_exp (by positivity)
    have h3 : Real.exp (2 * K / N₀) ≤ Real.exp (2 * K) := by
      apply Real.exp_le_exp.mpr
      apply div_le_self (by positivity)
      exact_mod_cast hN₁
    calc ‖gProd θ n w‖ ≤ ‖gProd θ n w‖ * Real.exp (2 * K / n) :=
          le_mul_of_one_le_right (norm_nonneg _) h2
      _ ≤ B₀ * Real.exp (2 * K / N₀) := h1
      _ ≤ M := by rw [hM]; gcongr
  refine fun n hn => ⟨hMbound n hn, fun m hm => ?_⟩
  have hn1 : 1 ≤ n := le_trans hN₁ hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have htel : ∀ m, n ≤ m → ‖gProd θ m w - gProd θ n w‖ ≤ 2 * M * K * (1 / n - 1 / m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm1 : 1 ≤ m := le_trans hn1 hm
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have h1 : ‖gProd θ (m + 1) w - gProd θ m w‖ ≤ M * (K / (m : ℝ) ^ 2) := by
        refine (hstep m (le_trans hn hm)).trans ?_
        gcongr
        exact hMbound m (le_trans hn hm)
      have h2 : M * (K / (m : ℝ) ^ 2) ≤ 2 * M * K * (1 / m - 1 / ((m : ℝ) + 1)) := by
        have : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * (m + 1)) := by
          field_simp
          ring
        rw [this]
        have h3 : K / (m : ℝ) ^ 2 ≤ 2 * K * (1 / ((m : ℝ) * (m + 1))) := by
          rw [div_le_iff₀ (by positivity)]
          field_simp
          nlinarith
        calc M * (K / (m : ℝ) ^ 2) ≤ M * (2 * K * (1 / ((m : ℝ) * (m + 1)))) := by gcongr
          _ = 2 * M * K * (1 / ((m : ℝ) * (m + 1))) := by ring
      calc ‖gProd θ (m + 1) w - gProd θ n w‖
          ≤ ‖gProd θ (m + 1) w - gProd θ m w‖ + ‖gProd θ m w - gProd θ n w‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * M * K * (1 / m - 1 / ((m : ℝ) + 1)) + 2 * M * K * (1 / n - 1 / m) :=
            add_le_add (h1.trans h2) ih
        _ = 2 * M * K * (1 / n - 1 / ((m + 1 : ℕ) : ℝ)) := by push_cast; ring
  refine (htel m hm).trans ?_
  have : 0 ≤ 1 / (m : ℝ) := by positivity
  have h2 : 2 * M * K * (1 / n - 1 / m) ≤ 2 * M * K * (1 / n) := by
    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc _ ≤ 2 * M * K * (1 / n) := h2
    _ = 2 * M * K / n := by ring

/-- The limit `G_θ(w) = lim_n g_n(w)`. -/
private noncomputable def gLim (θ : ℝ) (w : ℂ) : ℂ := limUnder atTop (fun n => gProd θ n w)

private lemma gLim_bounds {b : ℝ} (hb : 0 < b) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ M C : ℝ, 0 < M ∧ 0 ≤ C ∧
      ∀ θ ∈ Ioc 0 b, ∀ w ∈ closedBall (0 : ℂ) 3, ‖gLim θ w‖ ≤ M ∧
        ∀ n, N₀ ≤ n → ‖gProd θ n w‖ ≤ M ∧ ‖gLim θ w - gProd θ n w‖ ≤ C / n := by
  obtain ⟨N₀, hN₀, M, C, hM, hC, H⟩ := gProd_bounds hb
  refine ⟨N₀, hN₀, M, C, hM, hC, fun θ hθ w hw => ?_⟩
  have hcs : CauchySeq (fun n => gProd θ n w) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
    refine ⟨max N N₀ + 1, fun m hm => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((H θ hθ w hw _ (by omega)).2 m hm) ?_
    have h1 : (N : ℝ) < ((max N N₀ + 1 : ℕ) : ℝ) := by
      have : N < max N N₀ + 1 := by omega
      exact_mod_cast this
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  have hlim : Tendsto (fun n => gProd θ n w) atTop (𝓝 (gLim θ w)) := hcs.tendsto_limUnder
  have hdist : ∀ n, N₀ ≤ n → ‖gLim θ w - gProd θ n w‖ ≤ C / n := by
    intro n hn
    have : Tendsto (fun m => ‖gProd θ m w - gProd θ n w‖) atTop (𝓝 ‖gLim θ w - gProd θ n w‖) :=
      (hlim.sub_const _).norm
    refine le_of_tendsto this ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (H θ hθ w hw n hn).2 m hm
  refine ⟨?_, fun n hn => ⟨(H θ hθ w hw n hn).1, hdist n hn⟩⟩
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [eventually_ge_atTop N₀] with m hm
  exact (H θ hθ w hw m hm).1

private lemma differentiable_gProd (θ : ℝ) (n : ℕ) : Differentiable ℂ (gProd θ n) := by
  unfold gProd
  fun_prop

private lemma differentiableOn_gLim {θ : ℝ} (hθ : 0 < θ) :
    DifferentiableOn ℂ (gLim θ) (ball 0 3) := by
  obtain ⟨N₀, -, M, C, -, hC, H⟩ := gLim_bounds hθ
  have hU : TendstoUniformlyOn (fun n => gProd θ n) (gLim θ) atTop (ball 0 3) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
    filter_upwards [eventually_ge_atTop (max N N₀ + 1)] with n hn w hw
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((H θ ⟨hθ, le_rfl⟩ w (ball_subset_closedBall hw)).2 n
      (by omega)).2 ?_
    have h1 : (N : ℝ) < n := by
      have : N < n := by omega
      exact_mod_cast this
    rw [div_lt_iff₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])]
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  exact hU.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (differentiable_gProd θ n).differentiableOn) isOpen_ball

/-- The remainder `e^{iz} - 1 - iz + z^2 / 2` of the second-order Taylor polynomial. -/
private noncomputable def expRem (z : ℂ) : ℂ := cexp (z * I) - 1 - z * I + z ^ 2 / 2

/-- The entire function `(e^{iz} - 1 - iz + z^2 / 2) / z^2`, with its removable singularity at
`0` filled in. -/
private noncomputable def expRemQuot : ℂ → ℂ := dslope (dslope expRem 0) 0

private lemma expRem_zero : expRem 0 = 0 := by simp [expRem]

private lemma expRem_hasDerivAt_zero : HasDerivAt expRem 0 0 := by
  have h1 : HasDerivAt (fun z : ℂ => cexp (z * I)) (cexp (0 * I) * I) 0 :=
    (hasDerivAt_mul_const I).cexp
  have h2 := ((h1.sub_const 1).sub (hasDerivAt_mul_const I)).add
    ((hasDerivAt_pow 2 (0 : ℂ)).div_const 2)
  have hR : expRem = fun z => cexp (z * I) - 1 - z * I + z ^ 2 / 2 := rfl
  rw [hR]
  convert h2 using 1
  simp

private lemma differentiable_expRem : Differentiable ℂ expRem := by
  unfold expRem
  fun_prop

private lemma differentiable_expRemQuot : Differentiable ℂ expRemQuot := by
  have h1 : DifferentiableOn ℂ (dslope expRem 0) univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr differentiable_expRem.differentiableOn
  have h2 : DifferentiableOn ℂ expRemQuot univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr h1
  exact differentiableOn_univ.mp h2

private lemma sq_mul_expRemQuot (z : ℂ) : z ^ 2 * expRemQuot z = expRem z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [expRem_zero]
  · have h0 : dslope expRem 0 0 = 0 := by rw [dslope_same, expRem_hasDerivAt_zero.deriv]
    rw [expRemQuot, dslope_of_ne _ hz, slope_def_field, h0, dslope_of_ne _ hz, slope_def_field,
      expRem_zero]
    field_simp
    ring

private lemma norm_expRem_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖expRem z‖ ≤ 2 / 9 * ‖z‖ ^ 3 := by
  have hzI : ‖z * I‖ = ‖z‖ := by rw [norm_mul, Complex.norm_I, mul_one]
  have h := Complex.exp_bound (x := z * I) (by rwa [hzI]) (n := 3) (by norm_num)
  have hsum : ∑ m ∈ range 3, (z * I) ^ m / (m.factorial : ℂ) = 1 + z * I - z ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [hsum, hzI] at h
  have : expRem z = cexp (z * I) - (1 + z * I - z ^ 2 / 2) := by rw [expRem]; ring
  rw [this]
  refine h.trans (le_of_eq ?_)
  norm_num
  ring

private lemma norm_expRemQuot_le {z : ℂ} (hz : ‖z‖ ≤ 1) (hz0 : z ≠ 0) :
    ‖expRemQuot z‖ ≤ 2 / 9 * ‖z‖ := by
  have h1 := norm_expRem_le hz
  rw [← sq_mul_expRemQuot, norm_mul, norm_pow] at h1
  have hpos : 0 < ‖z‖ ^ 2 := by positivity
  have : ‖z‖ ^ 2 * ‖expRemQuot z‖ ≤ ‖z‖ ^ 2 * (2 / 9 * ‖z‖) := by nlinarith
  exact le_of_mul_le_mul_left this hpos

private lemma norm_cauchyPowerSeries_coeff_le {f : ℂ → ℂ} {M : ℝ}
    (hM : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ≤ M) (j : ℕ) :
    ‖(cauchyPowerSeries f 0 1).coeff j‖ ≤ M := by
  rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
  refine (norm_cauchyPowerSeries_le f 0 1 j).trans ?_
  have hint : ‖∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 1 θ)‖‖ ≤ M * |2 * π - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ _
    rw [norm_norm]
    exact hM _ (circleMap_mem_sphere 0 zero_le_one θ)
  have h1 := le_trans (Real.le_norm_self _) hint
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1
  rw [abs_one, inv_one, one_pow, mul_one]
  calc (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 1 θ)‖
      ≤ (2 * π)⁻¹ * (M * (2 * π)) := by gcongr
    _ = M := by field_simp

private lemma norm_sub_sum_cauchyPowerSeries_le {f : ℂ → ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall 0 1)) (hM : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ≤ M) (N : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖f z - ∑ j ∈ range N, (cauchyPowerSeries f 0 1).coeff j * z ^ j‖ ≤ 2 * M * ‖z‖ ^ N := by
  have hM0 : 0 ≤ M := by
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    exact (norm_nonneg _).trans (hM 1 h1)
  have hf' : DifferentiableOn ℂ f (closedBall 0 ((1 : NNReal) : ℝ)) := by simpa using hf
  have hps := hf'.hasFPowerSeriesOnBall one_pos
  have hz' : z ∈ Metric.eball (0 : ℂ) ((1 : NNReal) : ENNReal) := by
    rw [Metric.eball_coe, mem_ball_zero_iff]
    push_cast
    linarith
  have hs := hps.hasSum hz'
  simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, zero_add,
    NNReal.coe_one] at hs
  have htail := (hasSum_nat_add_iff' N).mpr hs
  have hz1 : ‖z‖ < 1 := by linarith
  have hgeom : HasSum (fun n : ℕ => M * ‖z‖ ^ N * ‖z‖ ^ n) (M * ‖z‖ ^ N * (1 - ‖z‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg _) hz1).mul_left _
  have hb := htail.norm_le_of_bounded hgeom (fun n => by
    rw [norm_mul, norm_pow, pow_add]
    calc ‖z‖ ^ n * ‖z‖ ^ N * ‖(cauchyPowerSeries f 0 1).coeff (n + N)‖
        ≤ ‖z‖ ^ n * ‖z‖ ^ N * M := by gcongr; exact norm_cauchyPowerSeries_coeff_le hM _
      _ = M * ‖z‖ ^ N * ‖z‖ ^ n := by ring)
  have hsum : ∑ j ∈ range N, (cauchyPowerSeries f 0 1).coeff j * z ^ j =
      ∑ i ∈ range N, z ^ i * (cauchyPowerSeries f 0 1).coeff i :=
    sum_congr rfl fun i _ => mul_comm _ _
  rw [hsum]
  refine hb.trans ?_
  have h2 : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc M * ‖z‖ ^ N * (1 - ‖z‖)⁻¹ ≤ M * ‖z‖ ^ N * 2 := by gcongr
    _ = 2 * M * ‖z‖ ^ N := by ring

/-- The analytic function `ρ(t)^m G_θ(e^{it} - 1)`, whose Taylor coefficients enter the
expansion. -/
private noncomputable def bFun (θ : ℝ) (m : ℕ) (t : ℂ) : ℂ :=
  expRemQuot t ^ m * gLim θ (cexp (t * I) - 1)

/-- The Taylor coefficients of `bFun θ m` at `0`, given by the Cauchy integral over the unit
circle. -/
private noncomputable def bCoeff (θ : ℝ) (m j : ℕ) : ℂ :=
  (cauchyPowerSeries (bFun θ m) 0 1).coeff j

private lemma norm_exp_mul_I_sub_one_le {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ‖cexp (t * I) - 1‖ ≤ 2 * ‖t‖ := by
  have hzI : ‖t * I‖ = ‖t‖ := by rw [norm_mul, Complex.norm_I, mul_one]
  have := Complex.norm_exp_sub_one_le (x := t * I) (by rwa [hzI])
  rwa [hzI] at this

private lemma differentiableOn_bFun {θ : ℝ} (hθ : 0 < θ) (m : ℕ) :
    DifferentiableOn ℂ (bFun θ m) (closedBall 0 1) := by
  have hmaps : MapsTo (fun t : ℂ => cexp (t * I) - 1) (closedBall 0 1) (ball 0 3) := by
    intro t ht
    rw [mem_closedBall_zero_iff] at ht
    rw [mem_ball_zero_iff]
    linarith [norm_exp_mul_I_sub_one_le ht]
  have h1 : DifferentiableOn ℂ (fun t : ℂ => gLim θ (cexp (t * I) - 1)) (closedBall 0 1) :=
    (differentiableOn_gLim hθ).comp (by fun_prop) hmaps
  exact (differentiable_expRemQuot.differentiableOn.pow m).mul h1

private lemma bFun_bounds {b : ℝ} (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧ ∀ θ ∈ Ioc 0 b, ∀ m : ℕ,
      (∀ j, ‖bCoeff θ m j‖ ≤ M) ∧ ∀ N : ℕ, ∀ t : ℂ, ‖t‖ ≤ 1 / 2 →
        ‖bFun θ m t - ∑ j ∈ range N, bCoeff θ m j * t ^ j‖ ≤ 2 * M * ‖t‖ ^ N := by
  obtain ⟨N₀, -, M, C, hM, -, H⟩ := gLim_bounds hb
  refine ⟨M, hM, fun θ hθ m => ?_⟩
  have hsph : ∀ t ∈ sphere (0 : ℂ) 1, ‖bFun θ m t‖ ≤ M := by
    intro t ht
    have ht1 : ‖t‖ = 1 := by simpa using ht
    have hw : cexp (t * I) - 1 ∈ closedBall (0 : ℂ) 3 := by
      rw [mem_closedBall_zero_iff]
      linarith [norm_exp_mul_I_sub_one_le ht1.le]
    have ht0 : t ≠ 0 := by
      intro h
      rw [h, norm_zero] at ht1
      exact zero_ne_one ht1
    have hr : ‖expRemQuot t‖ ≤ 1 := (norm_expRemQuot_le ht1.le ht0).trans (by rw [ht1]; norm_num)
    rw [bFun, norm_mul, norm_pow]
    calc ‖expRemQuot t‖ ^ m * ‖gLim θ (cexp (t * I) - 1)‖ ≤ 1 ^ m * M := by
          gcongr
          exact (H θ hθ _ hw).1
      _ = M := by simp
  exact ⟨fun j => norm_cauchyPowerSeries_coeff_le hsph j,
    fun N t ht => norm_sub_sum_cauchyPowerSeries_le (differentiableOn_bFun hθ.1 m) hsph N ht⟩

private lemma gLim_zero (θ : ℝ) : gLim θ 0 = 1 := by
  have h : (fun n => gProd θ n 0) = fun _ => 1 := by
    funext n
    simp [gProd]
  rw [gLim, h]
  exact tendsto_const_nhds.limUnder_eq

private lemma bCoeff_zero_zero {θ : ℝ} (hθ : 0 < θ) : bCoeff θ 0 0 = 1 := by
  obtain ⟨M, -, H⟩ := bFun_bounds hθ
  have h := (H θ ⟨hθ, le_rfl⟩ 0).2 1 0 (by simp)
  have h1 : bFun θ 0 0 = 1 := by simp [bFun, gLim_zero]
  have h2 : 1 - bCoeff θ 0 0 = 0 := by simpa [h1] using h
  exact (sub_eq_zero.mp h2).symm

/-- Since `ρ(t) = O(t)` at `0`, the function `ρ(t)^m G_θ(e^{it} - 1)` has no Taylor terms of order
less than `m`. -/
private lemma bCoeff_eq_zero_of_lt {θ : ℝ} (hθ : 0 < θ) {m j : ℕ} (hjm : j < m) :
    bCoeff θ m j = 0 := by
  obtain ⟨M, hM, H⟩ := bFun_bounds hθ
  have hθ' : θ ∈ Ioc 0 θ := ⟨hθ, le_rfl⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hlim : Tendsto (fun t : ℝ => 4 * M * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (4 * M)).tendsto 0).mono_left nhdsWithin_le_nhds
    refine norm_le_zero_iff.mp (ge_of_tendsto hlim ?_)
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ⟨ht0, ht⟩
    have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have hG : ‖gLim θ (cexp (t * I) - 1)‖ ≤ 2 * M := by
      simpa [bFun] using (H θ hθ' 0).2 0 t (by rwa [htn])
    have hρ : ‖expRemQuot t‖ ≤ t := by
      have := norm_expRemQuot_le (z := t) (by linarith) (by exact_mod_cast ht0.ne')
      linarith
    have hF : ‖bFun θ m t‖ ≤ t ^ (j + 1) * (2 * M) := by
      rw [bFun, norm_mul, norm_pow]
      gcongr
      exact (pow_le_pow_left₀ (norm_nonneg _) hρ m).trans
        (pow_le_pow_of_le_one ht0.le (by linarith) hjm)
    have hB := (H θ hθ' m).2 (j + 1) t (by rwa [htn])
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
      rw [ih i (mem_range.mp hi) ((mem_range.mp hi).trans hjm), zero_mul], zero_add, htn] at hB
    have h1 := norm_sub_le (bFun θ m t) (bFun θ m t - bCoeff θ m j * (t : ℂ) ^ j)
    rw [sub_sub_cancel, norm_mul, norm_pow, htn] at h1
    refine le_of_mul_le_mul_right ?_ (pow_pos ht0 j)
    calc ‖bCoeff θ m j‖ * t ^ j ≤ t ^ (j + 1) * (2 * M) + 2 * M * t ^ (j + 1) := by linarith
      _ = 4 * M * t * t ^ j := by ring

/-- The polynomial `c_j(s) = ∑_{m ≤ r} b_{m,j} s^{2m+j} / m!`. -/
private noncomputable def edgeCoeff (r : ℕ) (θ : ℝ) (j : ℕ) (s : ℝ) : ℂ :=
  ∑ m ∈ range (r + 1), bCoeff θ m j * (s : ℂ) ^ (2 * m + j) / (m.factorial : ℂ)

/-- The approximation `e^{-s²/2} ∑_{j ≤ r} c_j(s) h^j` to the characteristic function of the
normalised number of cycles, where `h = (θ log n)^{-1/2}`. -/
private noncomputable def edgeApprox (r : ℕ) (θ h s : ℝ) : ℂ :=
  (Real.exp (-(s ^ 2 / 2)) : ℂ) * ∑ j ∈ range (r + 1), edgeCoeff r θ j s * (h : ℂ) ^ j

private lemma abs_le_one_add_sq (s : ℝ) : |s| ≤ 1 + s ^ 2 := by
  nlinarith [sq_abs s, sq_nonneg (|s| - 1), abs_nonneg s]

private lemma pow_abs_le_one_add_sq_pow {p q : ℕ} (hpq : p ≤ q) (s : ℝ) :
    |s| ^ p ≤ (1 + s ^ 2) ^ q :=
  (pow_le_pow_left₀ (abs_nonneg s) (abs_le_one_add_sq s) p).trans
    (pow_le_pow_right₀ (by nlinarith [sq_nonneg s]) hpq)

private lemma one_add_sq_pow_le (K : ℕ) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    (1 + s ^ 2) ^ K ≤ K.factorial / c ^ K * Real.exp c * Real.exp (c * s ^ 2) := by
  have h := Real.pow_div_factorial_le_exp (c * (1 + s ^ 2)) (by positivity) K
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  have hcK : 0 < c ^ K := by positivity
  have e : Real.exp c * Real.exp (c * s ^ 2) = Real.exp (c * (1 + s ^ 2)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [mul_assoc, e, div_mul_eq_mul_div, le_div_iff₀ hcK]
  linarith

private lemma ewensCharFun_mul_exp_eq (θ : ℝ) (n : ℕ) {h : ℝ} (hh : h ^ 2 * (θ * Real.log n) = 1)
    (s : ℝ) :
    ewensCharFun θ n (h * s) * cexp (-(((θ * Real.log n) * (h * s) : ℝ) * I)) =
      (Real.exp (-(s ^ 2 / 2)) : ℂ) * cexp ((s : ℂ) ^ 2 * expRemQuot (h * s : ℝ)) *
        gProd θ n (cexp ((h * s : ℝ) * I) - 1) := by
  rw [ewensCharFun_eq_exp_mul, Complex.ofReal_exp]
  have key : ((θ * Real.log n : ℝ) : ℂ) * (cexp ((h * s : ℝ) * I) - 1) +
      (-(((θ * Real.log n) * (h * s) : ℝ) * I)) =
        ((-(s ^ 2 / 2) : ℝ) : ℂ) + (s : ℂ) ^ 2 * expRemQuot (h * s : ℝ) := by
    have h1 : cexp ((h * s : ℝ) * I) - 1 =
        expRem (h * s : ℝ) + (h * s : ℝ) * I - ((h * s : ℝ) : ℂ) ^ 2 / 2 := by
      rw [expRem]
      ring
    have h2 := sq_mul_expRemQuot ((h * s : ℝ) : ℂ)
    generalize θ * Real.log n = L at hh ⊢
    have hh' : (h : ℂ) ^ 2 * (L : ℂ) = 1 := by exact_mod_cast hh
    rw [h1, ← h2]
    push_cast
    linear_combination (s : ℂ) ^ 2 * (expRemQuot ((h : ℂ) * (s : ℂ)) - 1 / 2) * hh'
  calc cexp (((θ * Real.log n : ℝ) : ℂ) * (cexp ((h * s : ℝ) * I) - 1)) *
        gProd θ n (cexp ((h * s : ℝ) * I) - 1) * cexp (-(((θ * Real.log n) * (h * s) : ℝ) * I))
      = cexp (((θ * Real.log n : ℝ) : ℂ) * (cexp ((h * s : ℝ) * I) - 1) +
          (-(((θ * Real.log n) * (h * s) : ℝ) * I))) * gProd θ n (cexp ((h * s : ℝ) * I) - 1) := by
        rw [Complex.exp_add]
        ring
    _ = _ := by
        rw [key, Complex.exp_add]

private lemma central_bound (r : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ θ ∈ Ioc 0 b, ∀ n : ℕ, N₀ ≤ n → ∀ h : ℝ, 0 < h →
      h ^ 2 * (θ * Real.log n) = 1 → ∀ s : ℝ, |h * s| ≤ 1 / 2 →
        ‖ewensCharFun θ n (h * s) * cexp (-(((θ * Real.log n) * (h * s) : ℝ) * I)) -
            edgeApprox r θ h s‖ ≤ K * (h ^ (r + 1) + 1 / n) * Real.exp (-(s ^ 2 / 4)) := by
  obtain ⟨N₀, hN₀, Mg, Cg, hMg, hCg, HG⟩ := gLim_bounds hb
  obtain ⟨MB, hMB, HB⟩ := bFun_bounds hb
  set K₄ : ℝ := Cg + Mg + 2 * MB * (r + 1) with hK₄
  set c : ℝ := 5 / 36 with hc
  set K₅ : ℝ := (3 * r + 3).factorial / c ^ (3 * r + 3) * Real.exp c with hK₅
  refine ⟨N₀, hN₀, K₄ * K₅, by positivity, ?_⟩
  intro θ hθ n hn h hh0 hh s hs
  have hn1 : 1 ≤ n := le_trans hN₀ hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have htn : ‖((h * s : ℝ) : ℂ)‖ ≤ 1 / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hw3 : cexp ((h * s : ℝ) * I) - 1 ∈ closedBall (0 : ℂ) 3 := by
    rw [mem_closedBall_zero_iff]
    have := norm_exp_mul_I_sub_one_le (t := ((h * s : ℝ) : ℂ)) (by linarith)
    linarith
  obtain ⟨hGM, hGn⟩ := HG θ hθ _ hw3
  obtain ⟨-, hGdiff⟩ := hGn n hn
  have habs_t : |h * s| = h * |s| := by rw [abs_mul, abs_of_pos hh0]
  set z : ℂ := (s : ℂ) ^ 2 * expRemQuot (h * s : ℝ) with hz
  have hzb : ‖z‖ ≤ 2 / 9 * s ^ 2 * |h * s| := by
    rcases eq_or_ne s 0 with hs0 | hs0
    · simp [hz, hs0]
    · have ht0 : ((h * s : ℝ) : ℂ) ≠ 0 := by
        push_cast
        exact mul_ne_zero (by exact_mod_cast hh0.ne') (by exact_mod_cast hs0)
      have := norm_expRemQuot_le (z := ((h * s : ℝ) : ℂ)) (by linarith) ht0
      rw [hz, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      calc s ^ 2 * ‖expRemQuot (h * s : ℝ)‖ ≤ s ^ 2 * (2 / 9 * |h * s|) := by gcongr
        _ = 2 / 9 * s ^ 2 * |h * s| := by ring
  have hz9 : ‖z‖ ≤ s ^ 2 / 9 := by
    have : 2 / 9 * s ^ 2 * |h * s| ≤ 2 / 9 * s ^ 2 * (1 / 2) := by gcongr
    linarith
  have hzt : ‖z‖ ≤ s ^ 2 * |h * s| := by
    have : 0 ≤ s ^ 2 * |h * s| := by positivity
    linarith
  set w : ℂ := cexp ((h * s : ℝ) * I) - 1 with hw
  set S : ℂ := ∑ m ∈ range (r + 1), z ^ m / (m.factorial : ℂ) with hS
  have hid : ewensCharFun θ n (h * s) * cexp (-(((θ * Real.log n) * (h * s) : ℝ) * I)) -
      edgeApprox r θ h s = (Real.exp (-(s ^ 2 / 2)) : ℂ) * (cexp z * (gProd θ n w - gLim θ w) +
        (cexp z - S) * gLim θ w + ∑ m ∈ range (r + 1), ((s : ℂ) ^ (2 * m) / m.factorial) *
          (bFun θ m (h * s : ℝ) - ∑ j ∈ range (r + 1), bCoeff θ m j * ((h * s : ℝ) : ℂ) ^ j)) := by
    rw [ewensCharFun_mul_exp_eq θ n hh s, edgeApprox]
    have hi : S * gLim θ w =
        ∑ m ∈ range (r + 1), ((s : ℂ) ^ (2 * m) / m.factorial) * bFun θ m (h * s : ℝ) := by
      rw [hS, Finset.sum_mul]
      refine sum_congr rfl fun m _ => ?_
      rw [hz, bFun]
      ring
    have hii : ∑ j ∈ range (r + 1), edgeCoeff r θ j s * (h : ℂ) ^ j =
        ∑ m ∈ range (r + 1), ((s : ℂ) ^ (2 * m) / m.factorial) *
          ∑ j ∈ range (r + 1), bCoeff θ m j * ((h * s : ℝ) : ℂ) ^ j := by
      simp only [edgeCoeff, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun m _ => sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hii]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← hi]
    ring
  rw [hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  set P : ℝ := (1 + s ^ 2) ^ (3 * r + 3) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by nlinarith [sq_nonneg s])
  have hez : ‖cexp z‖ ≤ Real.exp (s ^ 2 / 9) :=
    (Complex.norm_exp_le_exp_norm z).trans (Real.exp_le_exp.mpr hz9)
  have he1 : 1 ≤ Real.exp (s ^ 2 / 9) := Real.one_le_exp (by positivity)
  have hT1 : ‖cexp z * (gProd θ n w - gLim θ w)‖ ≤ Real.exp (s ^ 2 / 9) * P * (Cg * (1 / n)) := by
    rw [norm_mul, norm_sub_rev]
    calc ‖cexp z‖ * ‖gLim θ w - gProd θ n w‖ ≤ Real.exp (s ^ 2 / 9) * (Cg / n) := by gcongr
      _ ≤ Real.exp (s ^ 2 / 9) * P * (Cg * (1 / n)) := by
        rw [mul_assoc]
        gcongr
        rw [div_eq_mul_one_div]
        exact le_mul_of_one_le_left (by positivity) hP1
  have hT2 : ‖(cexp z - S) * gLim θ w‖ ≤ Real.exp (s ^ 2 / 9) * P * (Mg * h ^ (r + 1)) := by
    rw [norm_mul]
    have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp z (r + 1)
    have h2 : (s ^ 2 * |h * s|) ^ (r + 1) ≤ h ^ (r + 1) * P := by
      rw [habs_t]
      have : (s ^ 2 * (h * |s|)) ^ (r + 1) = h ^ (r + 1) * |s| ^ (3 * r + 3) := by
        rw [← sq_abs s]
        ring
      rw [this]
      gcongr
      exact pow_abs_le_one_add_sq_pow le_rfl s
    calc ‖cexp z - S‖ * ‖gLim θ w‖ ≤ (‖z‖ ^ (r + 1) * Real.exp ‖z‖) * Mg := by
          gcongr
      _ ≤ (s ^ 2 * |h * s|) ^ (r + 1) * Real.exp (s ^ 2 / 9) * Mg := by gcongr
      _ ≤ h ^ (r + 1) * P * Real.exp (s ^ 2 / 9) * Mg := by gcongr
      _ = Real.exp (s ^ 2 / 9) * P * (Mg * h ^ (r + 1)) := by ring
  have hT3 : ‖∑ m ∈ range (r + 1), ((s : ℂ) ^ (2 * m) / m.factorial) *
      (bFun θ m (h * s : ℝ) - ∑ j ∈ range (r + 1), bCoeff θ m j * ((h * s : ℝ) : ℂ) ^ j)‖ ≤
        Real.exp (s ^ 2 / 9) * P * (2 * MB * (r + 1) * h ^ (r + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m ∈ range (r + 1), ‖((s : ℂ) ^ (2 * m) / m.factorial) *
        (bFun θ m (h * s : ℝ) - ∑ j ∈ range (r + 1), bCoeff θ m j * ((h * s : ℝ) : ℂ) ^ j)‖ ≤
          2 * MB * h ^ (r + 1) * P := by
      intro m hm
      have hmr : m ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hm)
      rw [norm_mul]
      have hB := (HB θ hθ m).2 (r + 1) _ htn
      rw [Complex.norm_real, Real.norm_eq_abs, habs_t] at hB
      have hsm : ‖(s : ℂ) ^ (2 * m) / (m.factorial : ℂ)‖ ≤ |s| ^ (2 * m) := by
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
        apply div_le_self (by positivity)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
      calc ‖(s : ℂ) ^ (2 * m) / (m.factorial : ℂ)‖ *
            ‖bFun θ m (h * s : ℝ) - ∑ j ∈ range (r + 1), bCoeff θ m j * ((h * s : ℝ) : ℂ) ^ j‖
          ≤ |s| ^ (2 * m) * (2 * MB * (h * |s|) ^ (r + 1)) := by gcongr
        _ = 2 * MB * h ^ (r + 1) * |s| ^ (2 * m + (r + 1)) := by ring
        _ ≤ 2 * MB * h ^ (r + 1) * P := by
          gcongr
          exact pow_abs_le_one_add_sq_pow (by omega) s
    calc ∑ m ∈ range (r + 1), ‖((s : ℂ) ^ (2 * m) / m.factorial) *
          (bFun θ m (h * s : ℝ) - ∑ j ∈ range (r + 1), bCoeff θ m j * ((h * s : ℝ) : ℂ) ^ j)‖
        ≤ ∑ _m ∈ range (r + 1), 2 * MB * h ^ (r + 1) * P := sum_le_sum hterm
      _ = (r + 1) * (2 * MB * h ^ (r + 1) * P) := by simp
      _ ≤ Real.exp (s ^ 2 / 9) * ((r + 1) * (2 * MB * h ^ (r + 1) * P)) :=
          le_mul_of_one_le_left (by positivity) he1
      _ = Real.exp (s ^ 2 / 9) * P * (2 * MB * (r + 1) * h ^ (r + 1)) := by ring
  have hX : ‖cexp z * (gProd θ n w - gLim θ w) + (cexp z - S) * gLim θ w +
      ∑ m ∈ range (r + 1), ((s : ℂ) ^ (2 * m) / m.factorial) *
        (bFun θ m (h * s : ℝ) - ∑ j ∈ range (r + 1), bCoeff θ m j * ((h * s : ℝ) : ℂ) ^ j)‖ ≤
          Real.exp (s ^ 2 / 9) * P * (K₄ * (h ^ (r + 1) + 1 / n)) := by
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add hT1 hT2) hT3).trans ?_
    have hE : 0 ≤ Real.exp (s ^ 2 / 9) * P := by positivity
    have hh1 : 0 ≤ h ^ (r + 1) := by positivity
    have hn1' : 0 ≤ 1 / (n : ℝ) := by positivity
    have hr1 : (0 : ℝ) ≤ r + 1 := by positivity
    rw [← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hE
    rw [hK₄]
    nlinarith [mul_nonneg hCg hh1, mul_nonneg hMg.le hn1',
      mul_nonneg (mul_nonneg hMB.le hr1) hn1']
  have hPb := one_add_sq_pow_le (3 * r + 3) (c := c) (by norm_num) s
  have hexp : Real.exp (-(s ^ 2 / 2)) * Real.exp (s ^ 2 / 9) * Real.exp (c * s ^ 2) =
      Real.exp (-(s ^ 2 / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add, hc]
    ring_nf
  have hpos : 0 ≤ K₄ * (h ^ (r + 1) + 1 / n) := by positivity
  calc Real.exp (-(s ^ 2 / 2)) * ‖cexp z * (gProd θ n w - gLim θ w) + (cexp z - S) * gLim θ w +
        ∑ m ∈ range (r + 1), ((s : ℂ) ^ (2 * m) / m.factorial) *
          (bFun θ m (h * s : ℝ) - ∑ j ∈ range (r + 1), bCoeff θ m j * ((h * s : ℝ) : ℂ) ^ j)‖
      ≤ Real.exp (-(s ^ 2 / 2)) * (Real.exp (s ^ 2 / 9) * P * (K₄ * (h ^ (r + 1) + 1 / n))) := by
        gcongr
    _ ≤ Real.exp (-(s ^ 2 / 2)) * (Real.exp (s ^ 2 / 9) * (K₅ * Real.exp (c * s ^ 2)) *
          (K₄ * (h ^ (r + 1) + 1 / n))) := by
        gcongr
    _ = K₄ * K₅ * (h ^ (r + 1) + 1 / n) *
          (Real.exp (-(s ^ 2 / 2)) * Real.exp (s ^ 2 / 9) * Real.exp (c * s ^ 2)) := by ring
    _ = K₄ * K₅ * (h ^ (r + 1) + 1 / n) * Real.exp (-(s ^ 2 / 4)) := by rw [hexp]

/-- The Gaussian Fourier integral `∫ e^{-s²/2} c_j(s) e^{-ixs} ds`. -/
private noncomputable def edgeIntegral (r : ℕ) (θ : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  ∫ s : ℝ, (Real.exp (-(s ^ 2 / 2)) : ℂ) * edgeCoeff r θ j s * cexp (-(((x * s : ℝ) : ℂ) * I))

private lemma norm_cexp_neg_real_mul_I (y : ℝ) : ‖cexp (-((y : ℂ) * I))‖ = 1 := by
  rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

private lemma norm_ewensCharFun_le {b : ℝ} (hb : 0 < b) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ M : ℝ, 0 < M ∧ ∀ θ ∈ Ioc 0 b, ∀ n, N₀ ≤ n → ∀ t : ℝ,
      ‖ewensCharFun θ n t‖ ≤ M * Real.exp (θ * Real.log n * (Real.cos t - 1)) := by
  obtain ⟨N₀, hN₀, M, C, hM, hC, H⟩ := gLim_bounds hb
  refine ⟨N₀, hN₀, M, hM, fun θ hθ n hn t => ?_⟩
  have hw : cexp (t * I) - 1 ∈ closedBall (0 : ℂ) 3 := by
    rw [mem_closedBall_zero_iff]
    calc ‖cexp (t * I) - 1‖ ≤ ‖cexp (t * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
      _ ≤ 3 := by norm_num
  rw [ewensCharFun_eq_exp_mul, norm_mul, Complex.norm_exp, mul_comm]
  gcongr
  · exact ((H θ hθ _ hw).2 n hn).1
  · apply le_of_eq
    rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]

private lemma norm_edgeCoeff_le (r : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ ∈ Ioc 0 b, ∀ j ∈ range (r + 1), ∀ s : ℝ,
      ‖edgeCoeff r θ j s‖ ≤ K * (1 + s ^ 2) ^ (3 * r) := by
  obtain ⟨MB, hMB, HB⟩ := bFun_bounds hb
  refine ⟨(r + 1) * MB, by positivity, fun θ hθ j hj s => ?_⟩
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [edgeCoeff]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ range (r + 1), ‖bCoeff θ m j * (s : ℂ) ^ (2 * m + j) / (m.factorial : ℂ)‖
      ≤ ∑ _m ∈ range (r + 1), MB * (1 + s ^ 2) ^ (3 * r) := by
        refine sum_le_sum fun m hm => ?_
        have hmr : m ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hm)
        have hf : (1 : ℝ) ≤ m.factorial := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
        rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast]
        calc ‖bCoeff θ m j‖ * |s| ^ (2 * m + j) / (m.factorial : ℝ)
            ≤ ‖bCoeff θ m j‖ * |s| ^ (2 * m + j) := div_le_self (by positivity) hf
          _ ≤ MB * (1 + s ^ 2) ^ (3 * r) := by
              gcongr
              · exact (HB θ hθ m).1 j
              · exact pow_abs_le_one_add_sq_pow (by omega) s
    _ = (r + 1) * MB * (1 + s ^ 2) ^ (3 * r) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

private lemma norm_gauss_mul_edgeCoeff_le (r : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ ∈ Ioc 0 b, ∀ j ∈ range (r + 1), ∀ s : ℝ,
      ‖(Real.exp (-(s ^ 2 / 2)) : ℂ) * edgeCoeff r θ j s‖ ≤ K * Real.exp (-(3 / 8) * s ^ 2) := by
  obtain ⟨Kc, hKc, HC⟩ := norm_edgeCoeff_le r hb
  set c : ℝ := 1 / 8 with hc
  refine ⟨Kc * ((3 * r).factorial / c ^ (3 * r) * Real.exp c), by positivity,
    fun θ hθ j hj s => ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 := HC θ hθ j hj s
  have h2 := one_add_sq_pow_le (3 * r) (c := c) (by norm_num) s
  have hexp : Real.exp (-(s ^ 2 / 2)) * Real.exp (c * s ^ 2) = Real.exp (-(3 / 8) * s ^ 2) := by
    rw [← Real.exp_add, hc]
    ring_nf
  calc Real.exp (-(s ^ 2 / 2)) * ‖edgeCoeff r θ j s‖
      ≤ Real.exp (-(s ^ 2 / 2)) * (Kc * (1 + s ^ 2) ^ (3 * r)) := by gcongr
    _ ≤ Real.exp (-(s ^ 2 / 2)) * (Kc * (((3 * r).factorial / c ^ (3 * r) * Real.exp c) *
          Real.exp (c * s ^ 2))) := by gcongr
    _ = Kc * ((3 * r).factorial / c ^ (3 * r) * Real.exp c) *
          (Real.exp (-(s ^ 2 / 2)) * Real.exp (c * s ^ 2)) := by ring
    _ = _ := by rw [hexp]

private lemma edgeApprox_eq_sum (r : ℕ) (θ h s : ℝ) :
    edgeApprox r θ h s = ∑ j ∈ range (r + 1),
      (h : ℂ) ^ j * ((Real.exp (-(s ^ 2 / 2)) : ℂ) * edgeCoeff r θ j s) := by
  rw [edgeApprox, Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

private lemma norm_edgeApprox_le (r : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ ∈ Ioc 0 b, ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ s : ℝ,
      ‖edgeApprox r θ h s‖ ≤ K * Real.exp (-(3 / 8) * s ^ 2) := by
  obtain ⟨K, hK, HK⟩ := norm_gauss_mul_edgeCoeff_le r hb
  refine ⟨(r + 1) * K, by positivity, fun θ hθ h hh0 hh1 s => ?_⟩
  rw [edgeApprox_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ range (r + 1), ‖(h : ℂ) ^ j * ((Real.exp (-(s ^ 2 / 2)) : ℂ) * edgeCoeff r θ j s)‖
      ≤ ∑ _j ∈ range (r + 1), K * Real.exp (-(3 / 8) * s ^ 2) := by
        refine sum_le_sum fun j hj => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh0]
        calc h ^ j * ‖(Real.exp (-(s ^ 2 / 2)) : ℂ) * edgeCoeff r θ j s‖
            ≤ 1 * (K * Real.exp (-(3 / 8) * s ^ 2)) := by
              gcongr
              · exact pow_le_one₀ hh0 hh1
              · exact HK θ hθ j hj s
          _ = K * Real.exp (-(3 / 8) * s ^ 2) := one_mul _
    _ = (r + 1) * K * Real.exp (-(3 / 8) * s ^ 2) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

private lemma continuous_edgeCoeff (r : ℕ) (θ : ℝ) (j : ℕ) : Continuous (edgeCoeff r θ j) := by
  unfold edgeCoeff
  fun_prop

private lemma integrable_gauss_mul_edgeCoeff (r : ℕ) {b : ℝ} (hb : 0 < b) {θ : ℝ} (hθ : θ ∈ Ioc 0 b)
    {j : ℕ} (hj : j ∈ range (r + 1)) (x : ℝ) :
    MeasureTheory.Integrable (fun s : ℝ =>
      (Real.exp (-(s ^ 2 / 2)) : ℂ) * edgeCoeff r θ j s * cexp (-(((x * s : ℝ) : ℂ) * I))) := by
  obtain ⟨K, hK, HK⟩ := norm_gauss_mul_edgeCoeff_le r hb
  refine MeasureTheory.Integrable.mono' ((integrable_exp_neg_mul_sq (b := 3 / 8)
    (by norm_num)).const_mul K) ?_ (Eventually.of_forall fun s => ?_)
  · have : Continuous (fun s : ℝ =>
        (Real.exp (-(s ^ 2 / 2)) : ℂ) * edgeCoeff r θ j s * cexp (-(((x * s : ℝ) : ℂ) * I))) := by
      have := continuous_edgeCoeff r θ j
      fun_prop
    exact this.aestronglyMeasurable
  · rw [norm_mul]
    have h1 : ‖cexp (-(((x * s : ℝ) : ℂ) * I))‖ = 1 := norm_cexp_neg_real_mul_I _
    rw [h1, mul_one]
    exact HK θ hθ j hj s

private lemma integral_edgeApprox_mul (r : ℕ) {b : ℝ} (hb : 0 < b) {θ : ℝ} (hθ : θ ∈ Ioc 0 b)
    (h x : ℝ) :
    ∫ s : ℝ, edgeApprox r θ h s * cexp (-(((x * s : ℝ) : ℂ) * I)) =
      ∑ j ∈ range (r + 1), (h : ℂ) ^ j * edgeIntegral r θ j x := by
  have h1 : ∀ s : ℝ, edgeApprox r θ h s * cexp (-(((x * s : ℝ) : ℂ) * I)) =
      ∑ j ∈ range (r + 1), (h : ℂ) ^ j *
        ((Real.exp (-(s ^ 2 / 2)) : ℂ) * edgeCoeff r θ j s * cexp (-(((x * s : ℝ) : ℂ) * I))) := by
    intro s
    rw [edgeApprox_eq_sum, Finset.sum_mul]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [MeasureTheory.integral_finsetSum]
  · refine sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_const_mul, edgeIntegral]
  · intro j hj
    exact (integrable_gauss_mul_edgeCoeff r hb hθ hj x).const_mul _

private lemma continuous_edgeApprox (r : ℕ) (θ h : ℝ) : Continuous (edgeApprox r θ h) := by
  unfold edgeApprox edgeCoeff
  fun_prop

/-- The rescaled characteristic function `s ↦ φ_n(h s) e^{-i λ h s}`. -/
private noncomputable def normCharFun (θ : ℝ) (n : ℕ) (lam h s : ℝ) : ℂ :=
  ewensCharFun θ n (h * s) * cexp (-(((lam * (h * s)) : ℝ) * I))

private lemma ewensProb_eq_integral_normCharFun {θ : ℝ} (hθ : 0 < θ) {n k : ℕ} (hk : k ≤ n) {sq : ℝ}
    (hsq : 0 < sq) (lam : ℝ) :
    (ewensProb θ n k : ℂ) = ((sq⁻¹ / (2 * π) : ℝ) : ℂ) *
      ∫ s : ℝ, (Ioc (-(π * sq)) (π * sq)).indicator (fun s => normCharFun θ n lam sq⁻¹ s *
        cexp (-(((((k : ℝ) - lam) / sq * s : ℝ) : ℂ) * I))) s := by
  set h := sq⁻¹ with hh_def
  have hh0 : 0 < h := inv_pos.mpr hsq
  have hhsq : h * sq = 1 := inv_mul_cancel₀ hsq.ne'
  set x := ((k : ℝ) - lam) / sq with hx
  have hkx : (k : ℝ) * h = lam * h + x := by
    rw [hx, hh_def]
    field_simp
    ring
  have hab' : -(π * sq) ≤ π * sq := by nlinarith [Real.pi_pos]
  rw [ewensProb_eq_integral hθ hk]
  have hcv := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ => ewensCharFun θ n t * cexp (-(k * t * I))) (c := h) (a := -(π * sq)) (b := π * sq)
    hh0.ne'
  have e1 : h * -(π * sq) = -π := by
    rw [mul_neg, ← mul_assoc, mul_comm h π, mul_assoc, hhsq, mul_one]
  have e2 : h * (π * sq) = π := by rw [← mul_assoc, mul_comm h π, mul_assoc, hhsq, mul_one]
  rw [e1, e2] at hcv
  have hF : ∀ s : ℝ, ewensCharFun θ n (h * s) * cexp (-(k * ((h * s : ℝ) : ℂ) * I)) =
      normCharFun θ n lam h s * cexp (-(((x * s : ℝ) : ℂ) * I)) := by
    intro s
    have h1 : (k : ℝ) * (h * s) = lam * (h * s) + x * s := by
      rw [← mul_assoc, hkx]
      ring
    have hc : (k : ℂ) * ((h * s : ℝ) : ℂ) = ((lam * (h * s) : ℝ) : ℂ) + ((x * s : ℝ) : ℂ) := by
      exact_mod_cast h1
    have hexp : cexp (-(k * ((h * s : ℝ) : ℂ) * I)) =
        cexp (-(((lam * (h * s)) : ℝ) * I)) * cexp (-(((x * s : ℝ) : ℂ) * I)) := by
      rw [← Complex.exp_add, hc]
      congr 1
      ring
    rw [normCharFun, hexp]
    ring
  have hcv' : (∫ t in (-π)..π, ewensCharFun θ n t * cexp (-(k * t * I))) =
      h • ∫ s in (-(π * sq))..(π * sq), ewensCharFun θ n (h * s) *
        cexp (-(k * ((h * s : ℝ) : ℂ) * I)) := by
    rw [hcv, smul_smul, mul_inv_cancel₀ hh0.ne', one_smul]
  rw [hcv']
  simp_rw [hF]
  rw [intervalIntegral.integral_of_le hab', ← MeasureTheory.integral_indicator measurableSet_Ioc,
    Complex.real_smul]
  push_cast
  ring

private lemma norm_edgeApprox_le_tail (r : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ KA : ℝ, 0 ≤ KA ∧ ∀ θ ∈ Ioc 0 b, ∀ sq : ℝ, 1 ≤ sq → ∀ s : ℝ, 1 / 2 < |sq⁻¹ * s| →
      ‖edgeApprox r θ sq⁻¹ s‖ ≤ KA * Real.exp (-(sq * sq / 32)) * Real.exp (-(1 / 4) * s ^ 2) := by
  obtain ⟨KA, hKA, HA⟩ := norm_edgeApprox_le r hb
  refine ⟨KA, hKA, fun θ hθ sq hsq1 s hs => ?_⟩
  have hsq0 : 0 < sq := by linarith
  have hh0 : 0 < sq⁻¹ := inv_pos.mpr hsq0
  have hh1 : sq⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq1
  refine (HA θ hθ sq⁻¹ hh0.le hh1 s).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  have h1 : 1 / 4 < (sq⁻¹ * s) ^ 2 := by
    have h2 := pow_lt_pow_left₀ hs (by norm_num : (0 : ℝ) ≤ 1 / 2) two_ne_zero
    rw [sq_abs] at h2
    linarith [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]
  have h3 : (sq⁻¹ * s) ^ 2 * (sq * sq) = s ^ 2 := by
    field_simp
  have h4 : 1 / 4 * (sq * sq) ≤ (sq⁻¹ * s) ^ 2 * (sq * sq) := by
    have : 0 ≤ sq * sq := by positivity
    exact mul_le_mul_of_nonneg_right h1.le this
  linarith

private lemma pointwise_bound (r : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∀ θ ∈ Ioc 0 b, ∀ n, N₀ ≤ n → ∀ sq : ℝ,
      1 ≤ sq → sq * sq = θ * Real.log n → ∀ x s : ℝ,
        ‖(Ioc (-(π * sq)) (π * sq)).indicator (fun s => normCharFun θ n (θ * Real.log n) sq⁻¹ s *
            cexp (-(((x * s : ℝ) : ℂ) * I))) s -
          edgeApprox r θ sq⁻¹ s * cexp (-(((x * s : ℝ) : ℂ) * I))‖ ≤
        K * (sq⁻¹ ^ (r + 1) + 1 / n + Real.exp (-(θ * Real.log n / 32))) *
            Real.exp (-(1 / 4) * s ^ 2) +
          (Ioc (-(π * sq)) (π * sq)).indicator
            (fun _ => K * Real.exp (-(c * (θ * Real.log n)))) s := by
  obtain ⟨N₂, hN₂, Kc, hKc, Hc⟩ := central_bound r hb
  obtain ⟨N₃, hN₃, Mo, hMo, Ho⟩ := norm_ewensCharFun_le hb
  obtain ⟨KA, hKA, HA⟩ := norm_edgeApprox_le_tail r hb
  set c₀ : ℝ := 1 - Real.cos (1 / 2) with hc₀
  have hc₀pos : 0 < c₀ := by
    have : Real.cos (1 / 2) < Real.cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three]) (by norm_num)
    rw [Real.cos_zero] at this
    linarith
  refine ⟨max N₂ N₃, le_trans hN₂ (le_max_left _ _), Kc + KA + Mo, c₀, by positivity, hc₀pos,
    ?_⟩
  intro θ hθ n hn sq hsq1 hsq_sq x s
  have hn2 : N₂ ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) hn
  have hsq0 : 0 < sq := by linarith
  set lam := θ * Real.log n with hlam_def
  set h := sq⁻¹ with hh_def
  have hh0 : 0 < h := inv_pos.mpr hsq0
  have hhsq : h * sq = 1 := inv_mul_cancel₀ hsq0.ne'
  have hh2 : h ^ 2 * lam = 1 := by
    rw [← hsq_sq]
    calc h ^ 2 * (sq * sq) = (h * sq) * (h * sq) := by ring
      _ = 1 := by rw [hhsq, one_mul]
  have hes : ‖cexp (-(((x * s : ℝ) : ℂ) * I))‖ = 1 := norm_cexp_neg_real_mul_I _
  set T : ℝ := h ^ (r + 1) + 1 / n + Real.exp (-(lam / 32)) with hT
  have hT1 : h ^ (r + 1) + 1 / n ≤ T := by
    rw [hT]
    have := Real.exp_pos (-(lam / 32))
    linarith
  have hT2 : Real.exp (-(lam / 32)) ≤ T := by
    rw [hT]
    have : 0 ≤ h ^ (r + 1) + 1 / (n : ℝ) := by positivity
    linarith
  have hK1 : Kc ≤ Kc + KA + Mo := by linarith
  have hK2 : KA ≤ Kc + KA + Mo := by linarith
  have hK3 : Mo ≤ Kc + KA + Mo := by linarith
  have hge : 0 ≤ Real.exp (-(1 / 4) * s ^ 2) := (Real.exp_pos _).le
  have hlam32 : sq * sq / 32 = lam / 32 := by rw [hsq_sq]
  have hA : 1 / 2 < |h * s| → ‖edgeApprox r θ h s‖ ≤
      (Kc + KA + Mo) * T * Real.exp (-(1 / 4) * s ^ 2) := by
    intro hs
    have h1 := HA θ hθ sq hsq1 s hs
    rw [hlam32] at h1
    refine h1.trans ?_
    gcongr
  by_cases hsI : s ∈ Ioc (-(π * sq)) (π * sq)
  · rw [Set.indicator_of_mem hsI, Set.indicator_of_mem hsI, ← sub_mul, norm_mul, hes, mul_one]
    by_cases hc : |h * s| ≤ 1 / 2
    · have h1 := Hc θ hθ n hn2 h hh0 hh2 s hc
      have h2 : Real.exp (-(s ^ 2 / 4)) = Real.exp (-(1 / 4) * s ^ 2) := by ring_nf
      rw [h2] at h1
      have h3 : Kc * (h ^ (r + 1) + 1 / n) * Real.exp (-(1 / 4) * s ^ 2) ≤
          (Kc + KA + Mo) * T * Real.exp (-(1 / 4) * s ^ 2) := by
        gcongr
      have h4 : 0 ≤ (Kc + KA + Mo) * Real.exp (-(c₀ * lam)) := by positivity
      rw [normCharFun]
      linarith
    · rw [not_le] at hc
      have hsabs : |s| ≤ π * sq := by
        rw [abs_le]
        exact ⟨(hsI.1).le, hsI.2⟩
      have hhs_pi : |h * s| ≤ π := by
        rw [abs_mul, abs_of_pos hh0]
        calc h * |s| ≤ h * (π * sq) := by gcongr
          _ = π := by rw [mul_comm π sq, ← mul_assoc, hhsq, one_mul]
      have hQs : ‖normCharFun θ n lam h s‖ ≤ (Kc + KA + Mo) * Real.exp (-(c₀ * lam)) := by
        rw [normCharFun, norm_mul, norm_cexp_neg_real_mul_I, mul_one]
        refine (Ho θ hθ n hn3 (h * s)).trans ?_
        have hcos : Real.cos (h * s) ≤ Real.cos (1 / 2) := by
          rw [← Real.cos_abs]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hhs_pi hc.le
        have hlam0 : 0 ≤ lam := by
          rw [← hsq_sq]
          positivity
        have h5 : lam * (Real.cos (h * s) - 1) ≤ -(c₀ * lam) := by
          rw [hc₀]
          have : lam * (Real.cos (h * s) - 1) ≤ lam * (Real.cos (1 / 2) - 1) := by gcongr
          linarith
        calc Mo * Real.exp (lam * (Real.cos (h * s) - 1)) ≤ Mo * Real.exp (-(c₀ * lam)) := by
              gcongr
          _ ≤ (Kc + KA + Mo) * Real.exp (-(c₀ * lam)) := by gcongr
      have h1 := hA hc
      calc ‖normCharFun θ n lam h s - edgeApprox r θ h s‖
          ≤ ‖normCharFun θ n lam h s‖ + ‖edgeApprox r θ h s‖ := norm_sub_le _ _
        _ ≤ (Kc + KA + Mo) * Real.exp (-(c₀ * lam)) +
              (Kc + KA + Mo) * T * Real.exp (-(1 / 4) * s ^ 2) := add_le_add hQs h1
        _ = _ := by ring
  · rw [Set.indicator_of_notMem hsI, Set.indicator_of_notMem hsI, zero_sub, norm_neg, norm_mul,
      hes, mul_one, add_zero]
    have hs' : 1 / 2 < |h * s| := by
      have hsabs : π * sq ≤ |s| := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hsI
        rcases hsI with h1 | h1
        · rw [abs_of_neg (by nlinarith [Real.pi_pos])]
          linarith
        · rw [abs_of_pos (by nlinarith [Real.pi_pos])]
          linarith
      rw [abs_mul, abs_of_pos hh0]
      have : h * (π * sq) ≤ h * |s| := by gcongr
      have h2 : h * (π * sq) = π := by rw [mul_comm π sq, ← mul_assoc, hhsq, one_mul]
      linarith [Real.pi_gt_three]
    exact hA hs'

private lemma integrable_dom (K T U sq : ℝ) :
    MeasureTheory.Integrable (fun s : ℝ => K * T * Real.exp (-(1 / 4) * s ^ 2) +
      (Ioc (-(π * sq)) (π * sq)).indicator (fun _ => K * U) s) := by
  refine ((integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).const_mul (K * T)).add ?_
  rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
  exact MeasureTheory.integrableOn_const measure_Ioc_lt_top.ne

private lemma integral_dom (K T U : ℝ) {sq : ℝ} (hsq : 0 < sq) :
    ∫ s : ℝ, (K * T * Real.exp (-(1 / 4) * s ^ 2) +
      (Ioc (-(π * sq)) (π * sq)).indicator (fun _ => K * U) s) =
        K * T * Real.sqrt (π / (1 / 4)) + 2 * π * sq * (K * U) := by
  have hint3 : MeasureTheory.Integrable ((Ioc (-(π * sq)) (π * sq)).indicator
      (fun _ : ℝ => K * U)) := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
    exact MeasureTheory.integrableOn_const measure_Ioc_lt_top.ne
  have hint4 : MeasureTheory.Integrable (fun s : ℝ => K * T * Real.exp (-(1 / 4) * s ^ 2)) :=
    (integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).const_mul (K * T)
  rw [MeasureTheory.integral_add hint4 hint3, MeasureTheory.integral_const_mul,
    integral_gaussian, MeasureTheory.integral_indicator_const _ measurableSet_Ioc,
    Real.volume_real_Ioc, smul_eq_mul, max_eq_left (by nlinarith [Real.pi_pos])]
  ring

private lemma main_estimate (r : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ N₁ : ℕ, ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∀ n : ℕ, N₁ ≤ n → ∀ θ ∈ Icc a b,
      1 ≤ θ * Real.log n → ∀ k : ℕ, k ≤ n →
        ‖(ewensProb θ n k : ℂ) - (((Real.sqrt (θ * Real.log n))⁻¹ / (2 * π) : ℝ) : ℂ) *
          ∑ j ∈ range (r + 1), (((Real.sqrt (θ * Real.log n))⁻¹ : ℝ) : ℂ) ^ j *
            edgeIntegral r θ j (((k : ℝ) - θ * Real.log n) / Real.sqrt (θ * Real.log n))‖ ≤
          K * ((Real.sqrt (θ * Real.log n))⁻¹ * ((Real.sqrt (θ * Real.log n))⁻¹ ^ (r + 1) +
            1 / n + Real.exp (-(θ * Real.log n / 32))) +
              Real.exp (-(c * (θ * Real.log n)))) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨N₀, hN₀, K, c, hK, hc, H⟩ := pointwise_bound r hb
  obtain ⟨KA, hKA, HA⟩ := norm_edgeApprox_le r hb
  refine ⟨N₀, K, c, hK, hc, ?_⟩
  intro n hn θ hθ hlam k hk
  have hθ0 : 0 < θ := lt_of_lt_of_le ha hθ.1
  have hθ' : θ ∈ Ioc 0 b := ⟨hθ0, hθ.2⟩
  set lam := θ * Real.log n with hlam_def
  have hlam0 : 0 < lam := by linarith
  set sq := Real.sqrt lam with hsq
  have hsq0 : 0 < sq := Real.sqrt_pos.mpr hlam0
  have hsq_sq : sq * sq = lam := Real.mul_self_sqrt hlam0.le
  have hsq1 : 1 ≤ sq := by
    rw [hsq]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt lam := Real.sqrt_le_sqrt hlam
  set h := sq⁻¹ with hh_def
  have hh0 : 0 < h := inv_pos.mpr hsq0
  have hhsq : h * sq = 1 := inv_mul_cancel₀ hsq0.ne'
  have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ hsq1
  set x := ((k : ℝ) - lam) / sq with hx
  set I₀ := Ioc (-(π * sq)) (π * sq) with hI₀
  have hP := ewensProb_eq_integral_normCharFun hθ0 hk hsq0 lam
  have hM := integral_edgeApprox_mul r hb hθ' h x
  have hQcont :
      Continuous (fun s => normCharFun θ n lam h s * cexp (-(((x * s : ℝ) : ℂ) * I))) := by
    unfold normCharFun ewensCharFun
    fun_prop
  have hint1 : MeasureTheory.Integrable (I₀.indicator
      (fun s => normCharFun θ n lam h s * cexp (-(((x * s : ℝ) : ℂ) * I)))) := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
    exact (hQcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hAcont : Continuous (fun s => edgeApprox r θ h s * cexp (-(((x * s : ℝ) : ℂ) * I))) := by
    have := continuous_edgeApprox r θ h
    fun_prop
  have hint2 : MeasureTheory.Integrable
      (fun s => edgeApprox r θ h s * cexp (-(((x * s : ℝ) : ℂ) * I))) := by
    refine MeasureTheory.Integrable.mono' ((integrable_exp_neg_mul_sq (b := 3 / 8)
      (by norm_num)).const_mul KA) hAcont.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    rw [norm_mul, norm_cexp_neg_real_mul_I, mul_one]
    exact HA θ hθ' h hh0.le hh1 s
  have hdiff : (ewensProb θ n k : ℂ) - ((h / (2 * π) : ℝ) : ℂ) *
      ∑ j ∈ range (r + 1), (h : ℂ) ^ j * edgeIntegral r θ j x =
        ((h / (2 * π) : ℝ) : ℂ) * ∫ s, (I₀.indicator
          (fun s => normCharFun θ n lam h s * cexp (-(((x * s : ℝ) : ℂ) * I))) s -
            edgeApprox r θ h s * cexp (-(((x * s : ℝ) : ℂ) * I))) := by
    rw [hP, ← hM, MeasureTheory.integral_sub hint1 hint2, mul_sub]
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  set T : ℝ := h ^ (r + 1) + 1 / n + Real.exp (-(lam / 32)) with hT
  set U : ℝ := Real.exp (-(c * lam)) with hU
  have hnorm := MeasureTheory.norm_integral_le_of_norm_le (integrable_dom K T U sq)
    (Eventually.of_forall fun s => H θ hθ' n hn sq hsq1 hsq_sq x s)
  rw [integral_dom K T U hsq0] at hnorm
  have hsqrt : Real.sqrt (π / (1 / 4)) ≤ 2 * π := by
    rw [show π / (1 / 4) = 4 * π by ring]
    calc Real.sqrt (4 * π) ≤ Real.sqrt ((2 * π) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith [Real.pi_gt_three]
      _ = 2 * π := Real.sqrt_sq (by positivity)
  have hpi : 0 < π := Real.pi_pos
  have hKT : 0 ≤ K * T := by positivity
  calc h / (2 * π) * ‖∫ s, (I₀.indicator
          (fun s => normCharFun θ n lam h s * cexp (-(((x * s : ℝ) : ℂ) * I))) s -
            edgeApprox r θ h s * cexp (-(((x * s : ℝ) : ℂ) * I)))‖
      ≤ h / (2 * π) * (K * T * Real.sqrt (π / (1 / 4)) + 2 * π * sq * (K * U)) := by gcongr
    _ ≤ h / (2 * π) * (K * T * (2 * π) + 2 * π * sq * (K * U)) := by gcongr
    _ = K * (h * T + (h * sq) * U) := by
        field_simp
    _ = K * (h * T + U) := by rw [hhsq, one_mul]

/-- The coefficient functions `H_j(x, θ) = e^{x²/2} (2π)^{-1/2} Re ∫ e^{-s²/2} c_j(s) e^{-ixs} ds`.
-/
private noncomputable def edgeH (r j : ℕ) (x θ : ℝ) : ℝ :=
  Real.exp (x ^ 2 / 2) / Real.sqrt (2 * π) * (edgeIntegral r θ j x).re

private lemma integrable_gauss_mul_pow_mul_cexp (k : ℕ) (x : ℝ) :
    MeasureTheory.Integrable fun s : ℝ =>
      (Real.exp (-(s ^ 2 / 2)) : ℂ) * (s : ℂ) ^ k * cexp (-(((x * s : ℝ) : ℂ) * I)) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    (s := k) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).norm
  refine h.mono' (by fun_prop) (Eventually.of_forall fun s => le_of_eq ?_)
  rw [norm_mul, norm_cexp_neg_real_mul_I, mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.norm_real, Real.rpow_natCast, mul_comm]
  ring_nf

/-- The Gaussian Fourier integral of a power is a Hermite polynomial times a Gaussian:
`∫ e^{-s²/2} s^k e^{-ixs} ds = (-i)^k (2π)^{1/2} e^{-x²/2} He_k(x)`. -/
private lemma integral_gauss_mul_pow_mul_cexp (k : ℕ) (x : ℝ) :
    ∫ s : ℝ, (Real.exp (-(s ^ 2 / 2)) : ℂ) * (s : ℂ) ^ k * cexp (-(((x * s : ℝ) : ℂ) * I)) =
      (-I) ^ k * ((Real.sqrt (2 * π) * Real.exp (-(x ^ 2 / 2)) *
        Polynomial.aeval x (Polynomial.hermite k) : ℝ) : ℂ) := by
  -- The `k`-th derivative of the characteristic function of the standard normal distribution
  have hchar : MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 1) =
      Complex.ofRealCLM ∘ fun t : ℝ => Real.exp (-(t ^ 2 / 2)) := by
    ext t
    simp [ProbabilityTheory.charFun_gaussianReal]
  have hsmooth : ContDiff ℝ k fun t : ℝ => Real.exp (-(t ^ 2 / 2)) := by fun_prop
  have hmom := MeasureTheory.iteratedDeriv_charFun (t := x)
    (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) k (ENNReal.natCast_ne_top k))
  rw [hchar, iteratedDeriv_eq_iteratedFDeriv,
    Complex.ofRealCLM.iteratedFDeriv_comp_left hsmooth.contDiffAt le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iterate,
    Polynomial.deriv_gaussian_eq_hermite_mul_gaussian, Complex.ofRealCLM_apply] at hmom
  have hneg : ∫ s : ℝ, (Real.exp (-(s ^ 2 / 2)) : ℂ) * (s : ℂ) ^ k *
      cexp (-(((x * s : ℝ) : ℂ) * I)) = (-1) ^ k * (Real.sqrt (2 * π) : ℂ) *
        ∫ s : ℝ, (s : ℂ) ^ k * cexp (x * s * I) ∂ProbabilityTheory.gaussianReal 0 1 := by
    rw [← MeasureTheory.integral_neg_eq_self,
      ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s => ?_)
    have hpi : (Real.sqrt (2 * π) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_sq,
      Complex.real_smul, neg_div, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_neg,
      mul_neg, neg_mul, neg_neg, neg_pow (s : ℂ) k]
    field_simp
  have hint : ∫ s : ℝ, (s : ℂ) ^ k * cexp (x * s * I) ∂ProbabilityTheory.gaussianReal 0 1 =
      (-I) ^ k * (((-1) ^ k * Polynomial.aeval x (Polynomial.hermite k) *
        Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [hmom, ← mul_assoc, ← mul_pow]
    simp
  have hsq : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
    rw [← mul_pow]
    simp
  rw [hneg, hint]
  push_cast
  linear_combination Real.sqrt (2 * π) * (-I) ^ k *
    ((Polynomial.aeval x (Polynomial.hermite k) : ℝ) : ℂ) * cexp (-(x ^ 2 / 2)) * hsq

private lemma edgeH_eq_sum_hermite (r j : ℕ) (x θ : ℝ) :
    edgeH r j x θ = ∑ m ∈ range (r + 1),
      (bCoeff θ m j * (-I) ^ (2 * m + j)).re / m.factorial *
        Polynomial.aeval x (Polynomial.hermite (2 * m + j)) := by
  have h1 : edgeIntegral r θ j x = ∑ m ∈ range (r + 1), bCoeff θ m j / ((m.factorial : ℝ) : ℂ) *
      ∫ s : ℝ, (Real.exp (-(s ^ 2 / 2)) : ℂ) * (s : ℂ) ^ (2 * m + j) *
        cexp (-(((x * s : ℝ) : ℂ) * I)) := by
    simp_rw [← MeasureTheory.integral_const_mul]
    rw [← MeasureTheory.integral_finsetSum _ fun m _ =>
      (integrable_gauss_mul_pow_mul_cexp (2 * m + j) x).const_mul _, edgeIntegral]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [edgeCoeff, Finset.mul_sum, Finset.sum_mul, Complex.ofReal_natCast]
    exact sum_congr rfl fun m _ => by ring
  have hexp : Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsqrt : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [edgeH, h1, Complex.re_sum, Finset.mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_gauss_mul_pow_mul_cexp, ← mul_assoc, Complex.re_mul_ofReal,
    div_mul_eq_mul_div (bCoeff θ m j), Complex.div_ofReal_re]
  set R := (bCoeff θ m j * (-I) ^ (2 * m + j)).re / (m.factorial : ℝ)
  set A : ℝ := Polynomial.aeval x (Polynomial.hermite (2 * m + j))
  calc Real.exp (x ^ 2 / 2) / Real.sqrt (2 * π) *
        (R * (Real.sqrt (2 * π) * Real.exp (-(x ^ 2 / 2)) * A))
      = Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) * (R * A) := by field_simp
    _ = R * A := by rw [hexp, one_mul]

/-- `H_j` is a polynomial of degree at most `3j`: only the `He_{2m+j}` with `m ≤ j` contribute. -/
private lemma exists_polynomial_edgeH {θ : ℝ} (hθ : 0 < θ) (r j : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 3 * j ∧ ∀ x, edgeH r j x θ = P.eval x := by
  refine ⟨∑ m ∈ range (r + 1),
    Polynomial.C ((bCoeff θ m j * (-I) ^ (2 * m + j)).re / m.factorial) *
      (Polynomial.hermite (2 * m + j)).map (algebraMap ℤ ℝ),
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_, fun x => ?_⟩
  · rcases lt_or_ge j m with hjm | hmj
    · simp [bCoeff_eq_zero_of_lt hθ hjm]
    · refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans ?_)
      rw [Polynomial.natDegree_hermite]
      omega
  · simp only [edgeH_eq_sum_hermite, Polynomial.eval_finsetSum, Polynomial.eval_C_mul,
      Polynomial.eval_map_algebraMap]

private lemma edgeH_zero {θ : ℝ} (hθ : 0 < θ) (r : ℕ) (x : ℝ) : edgeH r 0 x θ = 1 := by
  rw [edgeH_eq_sum_hermite, Finset.sum_eq_single 0]
  · simp [bCoeff_zero_zero hθ]
  · intro m _ hm
    simp [bCoeff_eq_zero_of_lt hθ (Nat.pos_of_ne_zero hm)]
  · simp

private lemma main_term_eq (r : ℕ) {θ : ℝ} (n k : ℕ) (hlam0 : 0 < θ * Real.log n) :
    Real.exp (-(((((k : ℝ) - θ * Real.log n) / Real.sqrt (θ * Real.log n)) ^ 2) / 2)) /
        Real.sqrt (2 * Real.pi * θ * Real.log n) *
        ∑ j ∈ Finset.range (r + 1),
          edgeH r j (((k : ℝ) - θ * Real.log n) / Real.sqrt (θ * Real.log n)) θ /
            Real.rpow (θ * Real.log n) ((j : ℝ) / 2) =
      ((((Real.sqrt (θ * Real.log n))⁻¹ / (2 * π) : ℝ) : ℂ) *
        ∑ j ∈ range (r + 1), (((Real.sqrt (θ * Real.log n))⁻¹ : ℝ) : ℂ) ^ j *
          edgeIntegral r θ j (((k : ℝ) - θ * Real.log n) / Real.sqrt (θ * Real.log n))).re := by
  set lam := θ * Real.log n with hlam
  set S := Real.sqrt lam with hS
  set X := ((k : ℝ) - lam) / S with hX
  have hS0 : 0 < S := Real.sqrt_pos.mpr hlam0
  have hsq2 : Real.sqrt (2 * Real.pi * θ * Real.log n) = Real.sqrt (2 * π) * S := by
    rw [show 2 * Real.pi * θ * Real.log n = (2 * π) * lam by rw [hlam]; ring]
    exact Real.sqrt_mul (by positivity) lam
  have hpi2 : Real.sqrt (2 * π) * Real.sqrt (2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
  have hrp : ∀ j : ℕ, Real.rpow lam ((j : ℝ) / 2) = S ^ j := by
    intro j
    rw [Real.rpow_eq_pow, hS, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]
    congr 1
    ring
  have hexp : Real.exp (-(X ^ 2 / 2)) * Real.exp (X ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]
    simp
  have hsqrt2 : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  rw [Complex.re_ofReal_mul, Complex.re_sum, hsq2, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hrp, ← Complex.ofReal_pow, Complex.re_ofReal_mul, edgeH]
  have hSj : 0 < S ^ j := pow_pos hS0 j
  set R := (edgeIntegral r θ j X).re
  calc Real.exp (-(X ^ 2 / 2)) / (Real.sqrt (2 * π) * S) *
        (Real.exp (X ^ 2 / 2) / Real.sqrt (2 * π) * R / S ^ j)
      = (Real.exp (-(X ^ 2 / 2)) * Real.exp (X ^ 2 / 2)) * R /
          ((Real.sqrt (2 * π) * Real.sqrt (2 * π)) * (S * S ^ j)) := by
        field_simp
    _ = 1 * R / ((2 * π) * (S * S ^ j)) := by rw [hexp, hpi2]
    _ = S⁻¹ / (2 * π) * (S⁻¹ ^ j * R) := by
        rw [inv_pow]
        field_simp

private lemma exists_Icc_of_isCompact {L : Set ℝ} (hL_compact : IsCompact L)
    (hL_positive : L ⊆ Set.Ioi 0) : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ L ⊆ Icc a b := by
  rcases L.eq_empty_or_nonempty with hL | hL
  · exact ⟨1, 1, one_pos, le_rfl, by simp [hL]⟩
  · obtain ⟨a, haL, ha⟩ := hL_compact.exists_isLeast hL
    obtain ⟨b, hbL, hb⟩ := hL_compact.exists_isGreatest hL
    exact ⟨a, b, hL_positive haL, ha hbL, fun y hy => ⟨ha hy, hb hy⟩⟩

private lemma tendsto_error_bound (r : ℕ) (K C₀ α : ℝ) (hα : 0 < α) :
    Tendsto (fun u : ℝ => K * (C₀ / u + 3 * (u ^ (r + 1) * Real.exp (-α * u)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => C₀ / u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun u : ℝ => u ^ (r + 1) * Real.exp (-α * u)) atTop (𝓝 0) := by
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((r + 1 : ℕ) : ℝ) α hα
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with u hu
    rw [Real.rpow_natCast]
  simpa using (h1.add (h2.const_mul 3)).const_mul K

private lemma final_bound (r : ℕ) {a θ K c ε : ℝ} (ha : 0 < a) (hθa : a ≤ θ) (hK : 0 ≤ K)
    (hc : 0 < c) {n : ℕ} (hlog1 : 1 ≤ Real.log n)
    (hlam : 1 ≤ θ * Real.log n) {E : ℝ}
    (hE : E ≤ K * ((Real.sqrt (θ * Real.log n))⁻¹ * ((Real.sqrt (θ * Real.log n))⁻¹ ^ (r + 1) +
      1 / n + Real.exp (-(θ * Real.log n / 32))) + Real.exp (-(c * (θ * Real.log n)))))
    (hf : K * ((Real.sqrt a)⁻¹ ^ (r + 2) / Real.sqrt (Real.log n) +
      3 * (Real.sqrt (Real.log n) ^ (r + 1) *
        Real.exp (-min 1 (min (a / 32) (c * a)) * Real.sqrt (Real.log n)))) < ε) :
    Real.rpow (Real.log n) (((r : ℝ) + 1) / 2) * E < ε := by
  have hθ0 : 0 < θ := lt_of_lt_of_le ha hθa
  set α := min 1 (min (a / 32) (c * a)) with hα_def
  have hα1 : α ≤ 1 := min_le_left _ _
  have hα2 : α ≤ a / 32 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hα3 : α ≤ c * a := le_trans (min_le_right _ _) (min_le_right _ _)
  set lam := θ * Real.log n with hlam_def
  have hlogn0 : 0 ≤ Real.log n := by linarith
  set u := Real.sqrt (Real.log n) with hu_def
  have hu1 : 1 ≤ u := by
    rw [hu_def]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (Real.log n) := Real.sqrt_le_sqrt hlog1
  have hu0 : 0 < u := by linarith
  have hu2 : u ^ 2 = Real.log n := Real.sq_sqrt hlogn0
  have hrpow : Real.rpow (Real.log n) (((r : ℝ) + 1) / 2) = u ^ (r + 1) := by
    rw [Real.rpow_eq_pow, hu_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hlogn0]
    congr 1
    push_cast
    ring
  set σ₀ := Real.sqrt a with hσ₀_def
  have hσ₀ : 0 < σ₀ := Real.sqrt_pos.mpr ha
  set σ := Real.sqrt θ with hσ_def
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr hθ0
  have hσσ₀ : σ₀ ≤ σ := Real.sqrt_le_sqrt hθa
  have hsqlam : Real.sqrt lam = σ * u := Real.sqrt_mul hθ0.le _
  have hsq1 : 1 ≤ Real.sqrt lam := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt lam := Real.sqrt_le_sqrt hlam
  set h := (Real.sqrt lam)⁻¹ with hh_def
  have hh : h = σ⁻¹ * u⁻¹ := by rw [hh_def, hsqlam, mul_inv]
  have hh0 : 0 < h := inv_pos.mpr (by linarith)
  have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ hsq1
  have hn_pos : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero] at hlog1
      linarith
    · exact_mod_cast h0
  have hinvn : 1 / (n : ℝ) = Real.exp (-(u ^ 2)) := by
    rw [hu2, Real.exp_neg, Real.exp_log hn_pos, one_div]
  have huu : u ≤ u ^ 2 := by nlinarith
  have hlam_ge : a * u ^ 2 ≤ lam := by
    rw [hlam_def, hu2]
    exact mul_le_mul_of_nonneg_right hθa hlogn0
  have b1 : u ^ (r + 1) * (h * h ^ (r + 1)) ≤ σ₀⁻¹ ^ (r + 2) / u := by
    have e : u ^ (r + 1) * (h * h ^ (r + 1)) = σ⁻¹ ^ (r + 2) / u := by
      have hu' : u ^ (r + 1) * u⁻¹ ^ (r + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hu0.ne', one_pow]
      rw [hh, mul_pow, div_eq_mul_inv]
      calc u ^ (r + 1) * (σ⁻¹ * u⁻¹ * (σ⁻¹ ^ (r + 1) * u⁻¹ ^ (r + 1)))
          = (u ^ (r + 1) * u⁻¹ ^ (r + 1)) * (σ⁻¹ * σ⁻¹ ^ (r + 1)) * u⁻¹ := by ring
        _ = σ⁻¹ ^ (r + 2) * u⁻¹ := by rw [hu', one_mul, ← pow_succ']
    rw [e]
    gcongr
  have b2 : u ^ (r + 1) * (h * (1 / n)) ≤ u ^ (r + 1) * Real.exp (-α * u) := by
    gcongr
    calc h * (1 / (n : ℝ)) ≤ 1 * Real.exp (-(u ^ 2)) := by
          rw [hinvn]
          gcongr
      _ ≤ Real.exp (-α * u) := by
          rw [one_mul]
          apply Real.exp_le_exp.mpr
          have : α * u ≤ 1 * u := mul_le_mul_of_nonneg_right hα1 hu0.le
          linarith
  have b3 : u ^ (r + 1) * (h * Real.exp (-(lam / 32))) ≤ u ^ (r + 1) * Real.exp (-α * u) := by
    gcongr
    calc h * Real.exp (-(lam / 32)) ≤ 1 * Real.exp (-α * u) := by
          gcongr
          have t1 : α * u ≤ a / 32 * u := mul_le_mul_of_nonneg_right hα2 hu0.le
          have t2 : a / 32 * u ≤ a / 32 * u ^ 2 := mul_le_mul_of_nonneg_left huu (by positivity)
          linarith
      _ = Real.exp (-α * u) := one_mul _
  have b4 : u ^ (r + 1) * Real.exp (-(c * lam)) ≤ u ^ (r + 1) * Real.exp (-α * u) := by
    gcongr
    have t1 : α * u ≤ c * a * u := mul_le_mul_of_nonneg_right hα3 hu0.le
    have t2 : c * a * u ≤ c * a * u ^ 2 := mul_le_mul_of_nonneg_left huu (by positivity)
    have t3 : c * (a * u ^ 2) ≤ c * lam := mul_le_mul_of_nonneg_left hlam_ge hc.le
    linarith
  calc Real.rpow (Real.log n) (((r : ℝ) + 1) / 2) * E
      ≤ u ^ (r + 1) * (K * (h * (h ^ (r + 1) + 1 / n + Real.exp (-(lam / 32))) +
          Real.exp (-(c * lam)))) := by
        rw [hrpow]
        gcongr
    _ = K * (u ^ (r + 1) * (h * h ^ (r + 1)) + u ^ (r + 1) * (h * (1 / n)) +
          u ^ (r + 1) * (h * Real.exp (-(lam / 32))) + u ^ (r + 1) * Real.exp (-(c * lam))) := by
        ring
    _ ≤ K * (σ₀⁻¹ ^ (r + 2) / u + u ^ (r + 1) * Real.exp (-α * u) +
          u ^ (r + 1) * Real.exp (-α * u) + u ^ (r + 1) * Real.exp (-α * u)) := by
        gcongr
    _ = K * (σ₀⁻¹ ^ (r + 2) / u + 3 * (u ^ (r + 1) * Real.exp (-α * u))) := by ring
    _ < ε := hf

end StirlingEdgeworth

/--
**Local Edgeworth expansion for the Ewens distribution.** Let $r \ge 0$ be an integer and let
$L \subseteq (0, \infty)$ be compact. For $\theta > 0$ and integers $n \ge 2$ and $1 \le k \le n$,
let $s(n, k)$ be the unsigned Stirling number of the first kind (the number of permutations of
$n$ elements with exactly $k$ cycles), let
$p_n(k; \theta) = \theta^k s(n, k) / (\theta (\theta + 1) \cdots (\theta + n - 1))$ be the
probability that an Ewens permutation with parameter $\theta$ has exactly $k$ cycles, and let
$x_n(k; \theta) = (k - \theta \log n) / \sqrt{\theta \log n}$. Then there are functions
$H_0, H_1, \dots : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ with the following properties.
For every $\theta \in L$ and every $j \ge 0$, the function $x \mapsto H_j(x, \theta)$ is a
polynomial of degree at most $3j$, and $H_0(x, \theta) = 1$ for all real $x$. For every
$\varepsilon > 0$ there is an $N \ge 2$ such that for all $n \ge N$, all $\theta \in L$ and all
integers $1 \le k \le n$, writing $x = x_n(k; \theta)$,
$$(\log n)^{(r+1)/2} \left| p_n(k; \theta) - \frac{e^{-x^2/2}}{\sqrt{2 \pi \theta \log n}}
\sum_{j=0}^{r} \frac{H_j(x, \theta)}{(\theta \log n)^{j/2}} \right| < \varepsilon.$$

The functions $H_j$ are bound existentially and may depend on both $r$ and $L$. The source gives
explicit polynomials; this statement gives no formula for them.

Source: Zakhar Kabluchko, Alexander Marynych, and Henning Sulzbach, "Mode and
Edgeworth Expansion for the Ewens Distribution and the Stirling Numbers,"
Journal of Integer Sequences 19 (2016), Article 16.8.8, Theorem (label
`theo:stirling_edgeworth`), lines 207–226, and for `H_0 = 1` the remark after
it, lines 227–233 (Ewens probability mass function at lines 143–146),
https://cs.uwaterloo.ca/journals/JIS/VOL19/Kabluchko/kabl2.tex
-/
public theorem stirling_edgeworth_expansion
    (r : ℕ)
    (L : Set ℝ)
    (hL_compact : IsCompact L)
    (hL_positive : L ⊆ Set.Ioi 0) :
    ∃ H : ℕ → ℝ → ℝ → ℝ,
      (∀ j, ∀ θ ∈ L, ∃ P : Polynomial ℝ, P.natDegree ≤ 3 * j ∧ ∀ x, H j x θ = P.eval x) ∧
      (∀ θ ∈ L, ∀ x, H 0 x θ = 1) ∧
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop, ∀ θ ∈ L, ∀ k ∈ Finset.Icc 1 n,
          Real.rpow (Real.log n) (((r : ℝ) + 1) / 2) *
              |θ ^ k * (Nat.stirlingFirst n k : ℝ) /
                  (∏ i ∈ Finset.range n, (θ + (i : ℝ))) -
                Real.exp (-(((((k : ℝ) - θ * Real.log n) /
                    Real.sqrt (θ * Real.log n)) ^ 2) / 2)) /
                  Real.sqrt (2 * Real.pi * θ * Real.log n) *
                  ∑ j ∈ Finset.range (r + 1),
                    H j (((k : ℝ) - θ * Real.log n) /
                      Real.sqrt (θ * Real.log n)) θ /
                      Real.rpow (θ * Real.log n) ((j : ℝ) / 2)| < ε := by
  obtain ⟨a, b, ha, hab, hLab⟩ := exists_Icc_of_isCompact hL_compact hL_positive
  refine ⟨edgeH r, fun j θ hθ => exists_polynomial_edgeH (hL_positive hθ) r j,
    fun θ hθ => edgeH_zero (hL_positive hθ) r, fun ε hε => ?_⟩
  obtain ⟨N₁, K, c, hK, hc, Hmain⟩ := main_estimate r ha hab
  have hα : 0 < min 1 (min (a / 32) (c * a)) :=
    lt_min one_pos (lt_min (by positivity) (by positivity))
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  filter_upwards [eventually_ge_atTop N₁, hlog.eventually_ge_atTop (max 1 (1 / a)),
    ((tendsto_error_bound r K ((Real.sqrt a)⁻¹ ^ (r + 2)) _ hα).comp hu).eventually
      (gt_mem_nhds hε)] with n hn hlogn hfn
  intro θ hθL k hk
  have hθ := hLab hθL
  have hθ0 : 0 < θ := lt_of_lt_of_le ha hθ.1
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hlog1 : 1 ≤ Real.log n := le_trans (le_max_left _ _) hlogn
  have hloga : 1 / a ≤ Real.log n := le_trans (le_max_right _ _) hlogn
  have hlam : 1 ≤ θ * Real.log n := by
    calc (1 : ℝ) = a * (1 / a) := by field_simp
      _ ≤ θ * Real.log n := mul_le_mul hθ.1 hloga (by positivity) hθ0.le
  have hlam0 : 0 < θ * Real.log n := by linarith
  have hM := Hmain n hn θ hθ hlam k hkn
  rw [main_term_eq r n k hlam0]
  have hp : θ ^ k * (Nat.stirlingFirst n k : ℝ) / (∏ i ∈ Finset.range n, (θ + (i : ℝ))) =
      ewensProb θ n k := rfl
  rw [hp]
  set Mc : ℂ := (((Real.sqrt (θ * Real.log n))⁻¹ / (2 * Real.pi) : ℝ) : ℂ) *
    ∑ j ∈ range (r + 1), (((Real.sqrt (θ * Real.log n))⁻¹ : ℝ) : ℂ) ^ j *
      edgeIntegral r θ j (((k : ℝ) - θ * Real.log n) / Real.sqrt (θ * Real.log n)) with hMc
  have hre : |ewensProb θ n k - Mc.re| ≤ ‖(ewensProb θ n k : ℂ) - Mc‖ := by
    have : ewensProb θ n k - Mc.re = ((ewensProb θ n k : ℂ) - Mc).re := by simp
    rw [this]
    exact Complex.abs_re_le_norm _
  exact final_bound r ha hθ.1 hK hc hlog1 hlam (hre.trans hM) hfn

end MetaMathlibExt
