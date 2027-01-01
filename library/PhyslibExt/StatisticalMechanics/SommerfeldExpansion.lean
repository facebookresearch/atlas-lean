/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!

# Sommerfeld expansion of Fermi–Dirac integrals

The low-temperature asymptotic expansion of an integral against the Fermi–Dirac occupation function,
in even powers of the thermal energy and uniformly in the chemical potential.

## i. Overview

Let `f T μ E = 1 / (exp ((E - μ) / (kB * T)) + 1)` be the Fermi–Dirac occupation of the energy `E`
at temperature `T` and chemical potential `μ`, and put `τ = kB * T`. As `T → 0⁺` the function `f`
tends to the step that is `1` below `μ` and `0` above it, and the integral of `H * f` tends to the
integral of `H` below `μ`. The Sommerfeld expansion gives the corrections in powers of `τ`.

The proof splits the integral at `μ`. At distance `y > 0` above `μ` the occupation is
`1 / (exp (y / τ) + 1)`, and at distance `y` below `μ` it is one minus the same number. So
`∫ E, H E * f T μ E` exceeds `∫ E in Iic μ, H E` by exactly

`∫ y in Ioi 0, (H (μ + y) - H (μ - y)) / (exp (y / τ) + 1)`.

Only the odd Taylor coefficients of `H` at `μ` survive in the difference `H (μ + y) - H (μ - y)`,
and each of them contributes a moment `∫ y in Ioi 0, y ^ k / (exp (y / τ) + 1)`, which is
`τ ^ (k + 1) * k ! * (1 - 2 ^ (-k)) * ζ(k + 1)`. The Taylor remainder is at most a constant times
`y ^ (2 * N - 1) + y ^ m` for every `y > 0` and every `μ` in the given compact interval: near `μ`
by Taylor's theorem, and far from `μ` because `H` grows at most polynomially. Its integral is
therefore `O(τ ^ (2 * N))`, uniformly in `μ`.

## ii. Key results

- `PhyslibExt.StatisticalMechanics.sommerfeld_expansion` : the Sommerfeld expansion to order
  `(kB * T) ^ 4` and to every even order.

## iii. Table of contents

- A. The moments of the Fermi–Dirac weight
- B. Integrals against the occupation function as integrals over the distance from `μ`
- C. The Taylor remainder, uniformly in the chemical potential
- D. The Sommerfeld expansion

## iv. References

- NIST Digital Library of Mathematical Functions, §25.5(i), (25.5.3), for the moments of section A.

-/

public section

open MeasureTheory Set Filter Topology Asymptotics Real
open scoped Nat

namespace PhyslibExt.StatisticalMechanics

/-!

## A. The moments of the Fermi–Dirac weight

-/

-- The alternating zeta series, `∑ (-1) ^ i / (i + 1) ^ s = (1 - 2 ^ (1 - s)) * ζ(s)` for `s > 1`.
private lemma hasSum_neg_one_pow_div_pow {s : ℕ} (hs : 1 < s) :
    HasSum (fun i : ℕ => (-1 : ℂ) ^ i / ((i : ℂ) + 1) ^ s)
      ((1 - 2 ^ (1 - (s : ℤ))) * riemannZeta s) := by
  have hsum : Summable fun i : ℕ => 1 / ((i : ℂ) + 1) ^ s := by
    have h : Summable fun i : ℕ => 1 / (i : ℂ) ^ s := by
      refine Summable.of_norm ?_
      simpa using Real.summable_one_div_nat_pow.2 hs
    simpa using (summable_nat_add_iff 1).2 h
  have hz : HasSum (fun i : ℕ => 1 / ((i : ℂ) + 1) ^ s) (riemannZeta s) := by
    have h := zeta_eq_tsum_one_div_nat_add_one_cpow (s := s) (by simpa using hs)
    simp only [Complex.cpow_natCast] at h
    rw [h]
    exact hsum.hasSum
  -- The terms with an even denominator sum to `2 ^ (-s) * ζ(s)`, and the others to the rest.
  have hodd : HasSum (fun i : ℕ => 1 / (((2 * i + 1 : ℕ) : ℂ) + 1) ^ s)
      ((2 ^ s)⁻¹ * riemannZeta s) := by
    refine (hz.mul_left ((2 : ℂ) ^ s)⁻¹).congr_fun fun i => ?_
    rw [show (((2 * i + 1 : ℕ) : ℂ) + 1) = 2 * (i + 1) by push_cast; ring, mul_pow, one_div,
      one_div, mul_inv]
  have heven : HasSum (fun i : ℕ => 1 / (((2 * i : ℕ) : ℂ) + 1) ^ s)
      (riemannZeta s - (2 ^ s)⁻¹ * riemannZeta s) := by
    have h : Summable fun i : ℕ => 1 / (((2 * i : ℕ) : ℂ) + 1) ^ s :=
      hsum.comp_injective (mul_right_injective₀ two_ne_zero)
    rw [← eq_sub_of_add_eq ((h.hasSum.even_add_odd hodd).unique hz)]
    exact h.hasSum
  have key := HasSum.even_add_odd (f := fun i : ℕ => (-1 : ℂ) ^ i / ((i : ℂ) + 1) ^ s)
    (by simpa using heven) (by simpa [pow_succ, neg_div] using hodd.neg)
  convert key using 1
  rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast]
  ring

-- The moments of `1 / (exp x + 1)` on `(0, ∞)`: the Mellin transform of its expansion in powers of
-- `exp (-x)`.
private lemma integral_pow_div_exp_add_one {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in Ioi (0 : ℝ), x ^ k / (exp x + 1) =
      k ! * (1 - 2 ^ (-(k : ℤ))) * (riemannZeta (k + 1)).re := by
  have hF : ∀ t ∈ Ioi (0 : ℝ), HasSum
      (fun i : ℕ => (-1 : ℂ) ^ i * (exp (-((i : ℝ) + 1) * t) : ℝ)) ((1 / (exp t + 1) : ℝ) : ℂ) := by
    intro t ht
    have h := (hasSum_geometric_of_abs_lt_one (r := -exp (-t)) (by
      rw [abs_neg, abs_of_pos (exp_pos _)]
      exact exp_lt_one_iff.2 (by simpa using ht))).mul_left (exp (-t))
    have h1 : exp (-t) * (1 - -exp (-t))⁻¹ = 1 / (exp t + 1) := by
      have := exp_pos t
      rw [exp_neg]
      field_simp
      rw [sub_neg_eq_add, div_self (by positivity)]
    rw [h1] at h
    refine (Complex.hasSum_ofReal.2 h).congr_fun fun i => ?_
    rw [show exp (-((i : ℝ) + 1) * t) = exp (-t) * exp (-t) ^ i by
      rw [← exp_nat_mul, ← exp_add]; ring_nf, neg_pow]
    push_cast
    ring
  have h := hasSum_mellin (a := fun i : ℕ => (-1 : ℂ) ^ i) (p := fun i : ℕ => (i : ℝ) + 1)
    (F := fun t => ((1 / (exp t + 1) : ℝ) : ℂ)) (s := ((k + 1 : ℕ) : ℂ))
    (fun i => Or.inr (by positivity)) (by rw [Complex.natCast_re]; positivity) hF (by
      have h : Summable fun i : ℕ => 1 / (i : ℝ) ^ (k + 1) :=
        Real.summable_one_div_nat_pow.2 (by omega)
      refine ((summable_nat_add_iff 1).2 h).congr fun i => ?_
      rw [Complex.natCast_re, Real.rpow_natCast]
      simp)
  have hmellin := h.unique (((hasSum_neg_one_pow_div_pow (s := k + 1) (by omega)).mul_left
    (Complex.Gamma ((k + 1 : ℕ) : ℂ))).congr_fun fun i => by
      push_cast [← Complex.cpow_natCast]
      ring)
  have hint : mellin (fun t => ((1 / (exp t + 1) : ℝ) : ℂ)) ((k + 1 : ℕ) : ℂ) =
      ((∫ x in Ioi (0 : ℝ), x ^ k / (exp x + 1) : ℝ) : ℂ) := by
    rw [mellin, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [show ((k + 1 : ℕ) : ℂ) - 1 = k by push_cast; ring, Complex.cpow_natCast, smul_eq_mul]
    push_cast
    ring
  rw [hint] at hmellin
  have hre := congrArg Complex.re hmellin
  rw [Complex.ofReal_re] at hre
  rw [hre]
  push_cast
  rw [Complex.Gamma_nat_eq_factorial, show (1 - ((k : ℤ) + 1)) = -(k : ℤ) by ring,
    show (k ! : ℂ) * ((1 - 2 ^ (-(k : ℤ))) * riemannZeta (k + 1)) =
      ((k ! * (1 - 2 ^ (-(k : ℤ))) : ℝ) : ℂ) * riemannZeta (k + 1) by push_cast; ring,
    Complex.re_ofReal_mul]

-- The moments at thermal energy `τ`, by scaling.
private lemma integral_pow_div_exp_div_add_one {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    ∫ y in Ioi (0 : ℝ), y ^ k / (exp (y / τ) + 1) =
      τ ^ (k + 1) * ∫ x in Ioi (0 : ℝ), x ^ k / (exp x + 1) := by
  have h := integral_comp_mul_left_Ioi (fun x => x ^ k / (exp x + 1)) 0 (inv_pos.2 hτ)
  rw [mul_zero, inv_inv, smul_eq_mul] at h
  rw [pow_succ, mul_assoc, ← h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [inv_mul_eq_div, div_pow]
  field_simp

-- A measurable function of at most polynomial growth is integrable against the weight.
private lemma integrableOn_div_exp_div_add_one {K : ℝ → ℝ} (hK : AEStronglyMeasurable K volume)
    {D : ℝ} {q : ℕ} (hKb : ∀ y > 0, |K y| ≤ D * (1 + y ^ q)) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun y => K y / (exp (y / τ) + 1)) (Ioi 0) := by
  have base (j : ℕ) : IntegrableOn (fun y : ℝ => y ^ j * exp (-(y / τ))) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := j) (b := τ⁻¹)
      (by linarith [j.cast_nonneg (α := ℝ)]) one_pos (inv_pos.2 hτ)).congr_fun (fun y _ => ?_)
      measurableSet_Ioi
    simp only [rpow_natCast, rpow_one]
    rw [neg_mul, inv_mul_eq_div]
  refine Integrable.mono' (((base 0).add (base q)).const_mul D) ?_ ?_
  · exact (hK.restrict.aemeasurable.div (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hpos := exp_pos (y / τ)
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    calc |K y| / (exp (y / τ) + 1) ≤ (D * (1 + y ^ q)) / exp (y / τ) :=
          div_le_div₀ ((abs_nonneg _).trans (hKb y hy)) (hKb y hy) hpos (by linarith)
      _ = _ := by
          simp only [Pi.add_apply, pow_zero, exp_neg]
          field_simp

/-!

## B. Integrals against the occupation function as integrals over the distance from `μ`

-/

-- Polynomial growth of `H`, measured from any `μ` with `|μ| ≤ R`.
private lemma exists_abs_add_le {H : ℝ → ℝ} {C p : ℝ} (hp : 0 ≤ p)
    (hH : ∀ E, |H E| ≤ C * (1 + |E| ^ p)) (R : ℝ) :
    ∃ D : ℝ, ∃ q : ℕ, 0 ≤ D ∧ ∀ μ, |μ| ≤ R → ∀ y, |H (μ + y)| ≤ D * (1 + |y| ^ q) := by
  set q := ⌈p⌉₊
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hH 1)
    simp only [abs_one, one_rpow] at this
    linarith
  refine ⟨C * (2 + 2 ^ q * (1 + |R| ^ q)), q, by positivity, fun μ hμ y => ?_⟩
  have h1 : |μ + y| ^ p ≤ 1 + |μ + y| ^ q := by
    rcases le_total |μ + y| 1 with h | h
    · linarith [rpow_le_one (abs_nonneg _) h hp, pow_nonneg (abs_nonneg (μ + y)) q]
    · have := rpow_le_rpow_of_exponent_le h (Nat.le_ceil p)
      rw [rpow_natCast] at this
      linarith
  have h2 : |μ + y| ^ q ≤ 2 ^ q * (|R| ^ q + |y| ^ q) := by
    calc |μ + y| ^ q ≤ (|R| + |y|) ^ q := by
          gcongr
          exact (abs_add_le μ y).trans (add_le_add_left (hμ.trans (le_abs_self R)) _)
      _ ≤ 2 ^ (q - 1) * (|R| ^ q + |y| ^ q) := add_pow_le (abs_nonneg _) (abs_nonneg _) q
      _ ≤ 2 ^ q * (|R| ^ q + |y| ^ q) := by
          gcongr
          · norm_num
          · omega
  have hy : 0 ≤ |y| ^ q := by positivity
  have hR : 0 ≤ |R| ^ q := by positivity
  have h2q : (0 : ℝ) < 2 ^ q := by positivity
  refine (hH _).trans ?_
  rw [mul_assoc]
  gcongr
  nlinarith [mul_nonneg h2q.le hy, mul_nonneg h2q.le (mul_nonneg hR hy), mul_nonneg h2q.le hR]

-- `H` is integrable below `μ`, as it vanishes below `E₀` and is locally integrable.
private lemma integrableOn_Iic_of_eq_zero {H : ℝ → ℝ} {E₀ : ℝ} (hH₀ : ∀ E < E₀, H E = 0)
    (hHloc : LocallyIntegrable H) (μ : ℝ) : IntegrableOn H (Iic μ) := by
  have h1 : IntegrableOn H (Iio E₀) :=
    integrableOn_zero.congr_fun (fun E hE => (hH₀ E hE).symm) measurableSet_Iio
  refine (h1.union (hHloc.integrableOn_isCompact (isCompact_Icc (a := E₀) (b := μ)))).mono_set
    fun E hE => ?_
  rcases lt_or_ge E E₀ with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hE⟩

-- The integral of `H` against the occupation function converges, and its difference from the
-- integral of `H` below `μ` is an integral over the distance `y` from `μ`.
private lemma integrable_and_integral_sub_eq {H : ℝ → ℝ} {μ τ : ℝ} (hI : IntegrableOn H (Iic μ))
    (h1 : IntegrableOn (fun y => H (μ + y) / (exp (y / τ) + 1)) (Ioi 0))
    (h2 : IntegrableOn (fun y => H (μ - y) / (exp (y / τ) + 1)) (Ioi 0)) :
    Integrable (fun E => H E * (1 / (exp ((E - μ) / τ) + 1))) ∧
      (∫ E, H E * (1 / (exp ((E - μ) / τ) + 1))) - ∫ E in Iic μ, H E =
        ∫ y in Ioi (0 : ℝ), (H (μ + y) - H (μ - y)) / (exp (y / τ) + 1) := by
  have hm1 := measurePreserving_add_left (volume : Measure ℝ) μ
  have he1 : MeasurableEmbedding fun x : ℝ => μ + x := measurableEmbedding_addLeft μ
  have hm2 := Measure.measurePreserving_sub_left (volume : Measure ℝ) μ
  have he2 : MeasurableEmbedding fun x : ℝ => μ - x :=
    (MeasurableEquiv.subLeft μ).measurableEmbedding
  have hs1 : (fun x : ℝ => μ + x) ⁻¹' Ioi μ = Ioi 0 := by ext x; simp
  have hs2 : (fun x : ℝ => μ - x) ⁻¹' Iio μ = Ioi 0 := by ext x; simp
  have hc1 (y : ℝ) : H (μ + y) * (1 / (exp ((μ + y - μ) / τ) + 1)) =
      H (μ + y) / (exp (y / τ) + 1) := by
    rw [add_sub_cancel_left, mul_one_div]
  have hc2 (y : ℝ) : H (μ - y) * (1 / (exp ((μ - (μ - y)) / τ) + 1)) =
      H (μ - y) / (exp (y / τ) + 1) := by
    rw [sub_sub_cancel, mul_one_div]
  have hi1 : IntegrableOn (fun E => H E * (1 / (exp ((E - μ) / τ) + 1))) (Ioi μ) := by
    rw [← hm1.integrableOn_comp_preimage he1, hs1]
    exact h1.congr_fun (fun y _ => (hc1 y).symm) measurableSet_Ioi
  have hi2 : IntegrableOn (fun E => H E * (1 / (exp ((μ - E) / τ) + 1))) (Iio μ) := by
    rw [← hm2.integrableOn_comp_preimage he2, hs2]
    exact h2.congr_fun (fun y _ => (hc2 y).symm) measurableSet_Ioi
  -- Below `μ`, one minus the occupation is the occupation at the mirror image of the energy.
  have hf (E : ℝ) : H E * (1 / (exp ((E - μ) / τ) + 1)) =
      H E - H E * (1 / (exp ((μ - E) / τ) + 1)) := by
    have h : exp ((μ - E) / τ) = (exp ((E - μ) / τ))⁻¹ := by
      rw [← exp_neg]
      congr 1
      ring
    have := exp_pos ((E - μ) / τ)
    rw [h]
    field_simp
    ring
  have hi3 : IntegrableOn (fun E => H E * (1 / (exp ((E - μ) / τ) + 1))) (Iio μ) :=
    ((hI.mono_set Iio_subset_Iic_self).sub hi2).congr_fun (fun E _ => (hf E).symm)
      measurableSet_Iio
  have hi4 : IntegrableOn (fun E => H E * (1 / (exp ((E - μ) / τ) + 1))) (Iic μ) :=
    (integrableOn_Iic_iff_integrableOn_Iio).2 hi3
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ, ← Iic_union_Ioi (a := μ)]
    exact hi4.union hi1
  · have e1 : ∫ E in Ioi μ, H E * (1 / (exp ((E - μ) / τ) + 1)) =
        ∫ y in Ioi 0, H (μ + y) / (exp (y / τ) + 1) := by
      rw [← hm1.setIntegral_preimage_emb he1, hs1]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ => hc1 y
    have e2 : ∫ E in Iio μ, H E * (1 / (exp ((μ - E) / τ) + 1)) =
        ∫ y in Ioi 0, H (μ - y) / (exp (y / τ) + 1) := by
      rw [← hm2.setIntegral_preimage_emb he2, hs2]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ => hc2 y
    have e3 : ∫ E in Iic μ, H E * (1 / (exp ((E - μ) / τ) + 1)) =
        (∫ E in Iic μ, H E) - ∫ E in Iio μ, H E * (1 / (exp ((μ - E) / τ) + 1)) := by
      rw [integral_Iic_eq_integral_Iio, integral_Iic_eq_integral_Iio,
        ← integral_sub (hI.mono_set Iio_subset_Iic_self) hi2]
      exact setIntegral_congr_fun measurableSet_Iio fun E _ => hf E
    rw [← intervalIntegral.integral_Iic_add_Ioi hi4 hi1, e1, e3, e2]
    simp only [sub_div]
    rw [integral_sub h1 h2]
    ring

/-!

## C. The Taylor remainder, uniformly in the chemical potential

-/

-- `1 - (-1) ^ k` keeps the odd terms of a sum, twice.
private lemma sum_range_one_sub_neg_one_pow_mul (c : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M + 1), (1 - (-1) ^ k) * c k =
      ∑ n ∈ Finset.Ico 1 (M + 1), 2 * c (2 * n - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1)]
    have h1 : (-1 : ℝ) ^ (2 * M + 1) = -1 := by rw [pow_succ, pow_mul]; simp
    have h2 : (-1 : ℝ) ^ (2 * M + 1 + 1) = 1 := by rw [pow_succ, h1]; norm_num
    rw [h1, h2, show 2 * (M + 1) - 1 = 2 * M + 1 by omega]
    ring

-- Taylor's theorem on `[0, δ]` for `y ↦ H (μ + y) - H (μ - y)`, whose derivatives of even order
-- vanish at `0`.
private lemma abs_sub_sub_sum_le {H : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {M : ℕ}
    (hH : ContDiffOn ℝ (2 * M + 1 : ℕ) H U) {μ δ B : ℝ} (hδ : 0 < δ)
    (hball : ∀ z, |z| ≤ δ → μ + z ∈ U)
    (hB : ∀ z, |z| ≤ δ → |iteratedDeriv (2 * M + 1) H (μ + z)| ≤ B) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ δ) :
    |H (μ + y) - H (μ - y) - ∑ n ∈ Finset.Ico 1 (M + 1),
        2 * (((2 * n - 1)! : ℝ)⁻¹ * y ^ (2 * n - 1) * iteratedDeriv (2 * n - 1) H μ)| ≤
      2 * B * y ^ (2 * M + 1) := by
  have hCD (z : ℝ) (hz : |z| ≤ δ) : ContDiffAt ℝ (2 * M + 1 : ℕ) H (μ + z) :=
    hH.contDiffAt (hU.mem_nhds (hball z hz))
  have habs {z : ℝ} (hz : z ∈ Icc 0 δ) : |z| ≤ δ := by rw [abs_of_nonneg hz.1]; exact hz.2
  have hp {z : ℝ} (hz : z ∈ Icc 0 δ) : ContDiffAt ℝ (2 * M + 1 : ℕ) (fun y => H (μ + y)) z :=
    (hCD z (habs hz)).comp z (by fun_prop)
  have hm {z : ℝ} (hz : z ∈ Icc 0 δ) : ContDiffAt ℝ (2 * M + 1 : ℕ) (fun y => H (μ - y)) z := by
    have h := hCD (-z) (by rw [abs_neg]; exact habs hz)
    rw [← sub_eq_add_neg] at h
    exact h.comp z (by fun_prop)
  have hg {z : ℝ} (hz : z ∈ Icc 0 δ) :
      ContDiffAt ℝ (2 * M + 1 : ℕ) (fun y => H (μ + y) - H (μ - y)) z := (hp hz).sub (hm hz)
  have hder {j : ℕ} (hj : j ≤ 2 * M + 1) {z : ℝ} (hz : z ∈ Icc 0 δ) :
      iteratedDerivWithin j (fun y => H (μ + y) - H (μ - y)) (Icc 0 δ) z =
        iteratedDeriv j H (μ + z) - (-1) ^ j * iteratedDeriv j H (μ - z) := by
    have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ (2 * M + 1 : ℕ) := by exact_mod_cast hj
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ) ((hg hz).of_le hj') hz,
      show (fun y => H (μ + y) - H (μ - y)) = (fun y => H (μ + y)) - fun y => H (μ - y) from rfl,
      iteratedDeriv_sub ((hp hz).of_le hj') ((hm hz).of_le hj'), iteratedDeriv_comp_const_add,
      iteratedDeriv_comp_const_sub]
    rfl
  have hT := taylor_mean_remainder_bound (f := fun y => H (μ + y) - H (μ - y)) (a := 0) (b := δ)
    (C := 2 * B) (n := 2 * M) (x := y)
    (by exact_mod_cast fun z hz => (hg hz).contDiffWithinAt) ⟨hy0, hy⟩ (fun z hz => by
      rw [hder le_rfl hz, Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have h1 := hB z (habs hz)
      have h2 := hB (-z) (by rw [abs_neg]; exact habs hz)
      rw [← sub_eq_add_neg] at h2
      linarith)
  have hsum : taylorWithinEval (fun y => H (μ + y) - H (μ - y)) (2 * M) (Icc 0 δ) 0 y =
      ∑ n ∈ Finset.Ico 1 (M + 1),
        2 * (((2 * n - 1)! : ℝ)⁻¹ * y ^ (2 * n - 1) * iteratedDeriv (2 * n - 1) H μ) := by
    rw [taylor_within_apply, ← sum_range_one_sub_neg_one_pow_mul fun k =>
      ((k ! : ℝ)⁻¹ * y ^ k * iteratedDeriv k H μ)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [hder (by omega) ⟨le_rfl, hδ.le⟩, smul_eq_mul, sub_zero, add_zero, sub_zero]
    ring
  rw [hsum, Real.norm_eq_abs, sub_zero] at hT
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simpa using hδ.le))
  exact hT.trans (div_le_self (by positivity)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)))

-- The Taylor remainder is bounded for all `y > 0` by the sum of two powers of `y`, with the same
-- constant for all `μ` in a compact interval near which `H` is smooth.
private lemma exists_abs_sub_sub_sum_le {H : ℝ → ℝ} {μ₁ μ₂ D : ℝ} {q : ℕ} (hD : 0 ≤ D)
    (hgr : ∀ μ ∈ Icc μ₁ μ₂, ∀ y, |H (μ + y)| ≤ D * (1 + |y| ^ q)) {N : ℕ}
    {U : Set ℝ} (hU : IsOpen U) (hsub : Icc μ₁ μ₂ ⊆ U) (hH : ContDiffOn ℝ (2 * N : ℕ) H U) :
    ∃ A : ℝ, ∃ m : ℕ, 0 ≤ A ∧ 2 * N ≤ m + 1 ∧ ∀ μ ∈ Icc μ₁ μ₂, ∀ y > 0,
      |H (μ + y) - H (μ - y) - ∑ n ∈ Finset.Ico 1 N,
          2 * (((2 * n - 1)! : ℝ)⁻¹ * y ^ (2 * n - 1) * iteratedDeriv (2 * n - 1) H μ)| ≤
        A * (y ^ (2 * N - 1) + y ^ m) := by
  have hdiff {μ y : ℝ} (hμ : μ ∈ Icc μ₁ μ₂) (hy : 0 < y) :
      |H (μ + y) - H (μ - y)| ≤ 2 * D * (1 + y ^ q) := by
    have h1 := hgr μ hμ y
    have h2 := hgr μ hμ (-y)
    rw [abs_neg, ← sub_eq_add_neg] at h2
    rw [abs_of_pos hy] at h1 h2
    linarith [abs_sub (H (μ + y)) (H (μ - y))]
  rcases N with _ | M
  · refine ⟨2 * D, q, by positivity, by omega, fun μ hμ y hy => ?_⟩
    simpa using hdiff hμ hy
  -- `B j` bounds the `j`-th derivative on a closed `δ`-neighbourhood of the interval.
  obtain ⟨δ, hδ, hδU⟩ :=
    (isCompact_Icc (a := μ₁) (b := μ₂)).exists_cthickening_subset_open hU hsub
  have hball {μ z : ℝ} (hμ : μ ∈ Icc μ₁ μ₂) (hz : |z| ≤ δ) :
      μ + z ∈ Metric.cthickening δ (Icc μ₁ μ₂) :=
    Metric.mem_cthickening_of_dist_le _ μ _ _ hμ (by simpa [Real.dist_eq] using hz)
  have hbd (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ (j ≤ 2 * M + 1 → ∀ E ∈ Metric.cthickening δ (Icc μ₁ μ₂),
      |iteratedDeriv j H E| ≤ B) := by
    by_cases hj : j ≤ 2 * M + 1
    · have hc : ContinuousOn (iteratedDeriv j H) U :=
        (hH.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : j ≤ 2 * (M + 1)))
          hU.uniqueDiffOn).congr (iteratedDerivWithin_of_isOpen hU).symm
      obtain ⟨B, hB⟩ :=
        (isCompact_Icc (a := μ₁) (b := μ₂)).cthickening.exists_bound_of_continuousOn (hc.mono hδU)
      exact ⟨max B 0, le_max_right _ _, fun _ E hE => (hB E hE).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h => absurd h hj⟩
  choose B hB0 hB using hbd
  -- Beyond `δ`, every power up to the `m`-th is at most `A * y ^ m`.
  set m := max q (2 * M + 1)
  set A := (1 + δ⁻¹) ^ m
  have hA : 0 ≤ A := by positivity
  have hpow {j : ℕ} (hj : j ≤ m) {y : ℝ} (hy : δ < y) : y ^ j ≤ A * y ^ m := by
    have hy0 : 0 < y := hδ.trans hy
    have h1 : 1 ≤ y * (1 + δ⁻¹) := by
      have : 1 ≤ y * δ⁻¹ := by rw [← div_eq_mul_inv, one_le_div hδ]; exact hy.le
      nlinarith
    calc y ^ j ≤ y ^ j * (y * (1 + δ⁻¹)) ^ (m - j) :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
      _ = (1 + δ⁻¹) ^ (m - j) * y ^ m := by
          rw [mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
          ring
      _ ≤ A * y ^ m := by
          have : 1 ≤ 1 + δ⁻¹ := le_add_of_nonneg_right (by positivity)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ this (Nat.sub_le m j)) (by positivity)
  set S := ∑ n ∈ Finset.Ico 1 (M + 1), 2 * B (2 * n - 1) * A
  have hS : 0 ≤ S := Finset.sum_nonneg fun n _ => by have := hB0 (2 * n - 1); positivity
  have hB' := hB0 (2 * M + 1)
  refine ⟨2 * B (2 * M + 1) + (4 * D * A + S), m, by positivity, by omega, fun μ hμ y hy => ?_⟩
  have hym : 0 < y ^ m := by positivity
  have hyM : 0 < y ^ (2 * M + 1) := by positivity
  rw [show 2 * (M + 1) - 1 = 2 * M + 1 by omega]
  rcases le_or_gt y δ with hyδ | hyδ
  · have h := abs_sub_sub_sum_le hU
      (hH.of_le (by exact_mod_cast (by omega : 2 * M + 1 ≤ 2 * (M + 1)))) hδ
      (fun z hz => hδU (hball hμ hz)) (fun z hz => hB _ le_rfl _ (hball hμ hz)) hy.le hyδ
    refine h.trans ?_
    have h1 : 0 ≤ 4 * D * A + S := by positivity
    nlinarith [mul_nonneg h1 hyM.le, mul_nonneg h1 hym.le, mul_nonneg hB' hym.le]
  · have h1 : |∑ n ∈ Finset.Ico 1 (M + 1),
        2 * (((2 * n - 1)! : ℝ)⁻¹ * y ^ (2 * n - 1) * iteratedDeriv (2 * n - 1) H μ)| ≤
          S * y ^ m := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_Ico] at hn
      have h2 := hB (2 * n - 1) (by omega) (μ + 0) (hball hμ (by simpa using hδ.le))
      rw [add_zero] at h2
      have h3 : ((2 * n - 1)! : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))
      have h4 := hpow (j := 2 * n - 1) (by omega) hyδ
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos (by positivity : 0 < y ^ (2 * n - 1)),
        abs_of_nonneg (by positivity : 0 ≤ ((2 * n - 1)! : ℝ)⁻¹)]
      calc 2 * (((2 * n - 1)! : ℝ)⁻¹ * y ^ (2 * n - 1) * |iteratedDeriv (2 * n - 1) H μ|) ≤
            2 * (1 * (A * y ^ m) * B (2 * n - 1)) := by gcongr
        _ = _ := by ring
    have h2 := hdiff hμ hy
    have h3 := hpow (j := 0) (by omega) hyδ
    have h4 := hpow (j := q) (by omega) hyδ
    rw [pow_zero] at h3
    have h5 : 2 * D * (1 + y ^ q) ≤ 2 * D * (A * y ^ m + A * y ^ m) := by gcongr
    refine (abs_sub _ _).trans ?_
    nlinarith [mul_nonneg hB' hym.le, mul_nonneg hB' hyM.le,
      mul_nonneg (by positivity : 0 ≤ 4 * D * A + S) hyM.le]

/-!

## D. The Sommerfeld expansion

-/

/-- **Sommerfeld expansion of Fermi–Dirac integrals.** Let `kB > 0`, and let
`f T μ E = 1 / (exp ((E - μ) / (kB * T)) + 1)` be the Fermi–Dirac occupation of the energy `E` at
temperature `T` and chemical potential `μ`. Let `H : ℝ → ℝ` vanish below some energy `E₀`, be
locally integrable, and satisfy `|H E| ≤ C * (1 + |E| ^ p)` for every `E`, where `C` and `p` are
real constants with `p ≥ 0`. Let `[μ₁, μ₂]` be a compact interval of chemical potentials (parts 2
and 3 say nothing if `μ₂ < μ₁`, when it is empty). For `n ≥ 1` put
`a n = 2 * (1 - 2 ^ (1 - 2 * n)) * ζ(2 * n)`, with `ζ` the Riemann zeta function (Lean takes the
real part of `ζ(2 * n)`, which is a real number). Then:

1. for every real `μ`, the function `H` is integrable on `(-∞, μ]`, and `E ↦ H E * f T μ E` is
   integrable on `ℝ` for every `T > 0`, so the integrals below converge;
2. if `H` is of class `C ^ 4` on an open neighbourhood of `[μ₁, μ₂]`, then as `T → 0⁺`, uniformly
   for `μ ∈ [μ₁, μ₂]`, the integral `∫ E, H E * f T μ E` over `ℝ` equals
   `(∫ E in Iic μ, H E) + π ^ 2 / 6 * (kB * T) ^ 2 * H' μ + O((kB * T) ^ 4)`;
3. for every natural number `N`, if `H` is of class `C ^ (2 * N)` on an open neighbourhood of
   `[μ₁, μ₂]`, then as `T → 0⁺`, uniformly for `μ ∈ [μ₁, μ₂]`, the same integral equals
   `∫ E in Iic μ, H E`, plus the sum over `1 ≤ n < N` of
   `a n * (kB * T) ^ (2 * n) * H⁽²ⁿ⁻¹⁾ μ`, plus `O((kB * T) ^ (2 * N))`;
4. `a 1 = π ^ 2 / 6` and `a 2 = 7 * π ^ 4 / 360`.

Here `H' μ` is the derivative of `H` at `μ`, and `H⁽²ⁿ⁻¹⁾ μ` is its derivative of order `2 * n - 1`.
Uniformly means that there are constants `M` and `T₀ > 0` for which the error is at most `M` times
the stated power of `kB * T` whenever `0 < T < T₀` and `μ ∈ [μ₁, μ₂]`; in Lean this is `=O` along
the product of `𝓝[>] 0` and the principal filter of `[μ₁, μ₂]`. For `N ≤ 1` the sum is empty, and
for `N = 0` part 3 says that the error is bounded. In the physical setting `H` vanishes below the
bottom `E₀` of a band and `E₀ < μ₁`; that inequality is not needed.

Source: A. Sommerfeld, *Zur Elektronentheorie der Metalle auf Grund der Fermischen Statistik*,
Zeitschrift für Physik 47 (1928), 1–32 (not read; unverified), and N. W. Ashcroft and N. D. Mermin,
*Solid State Physics*, Holt, Rinehart and Winston, 1976, Appendix C, Eqs. (C.1)–(C.14), pp. 760–761
(not read; unverified). The integrals of `x ^ (2 * n - 1) / (exp x + 1)` over `(0, ∞)`, which give
the coefficients `a n`, are in the [NIST Digital Library of Mathematical Functions (§25.5(i),
(25.5.3))][nistdlmf]. The statement in this form, including part 1 and the uniformity in `μ`, is
derived here. -/
theorem sommerfeld_expansion {kB : ℝ} (hkB : 0 < kB) {H : ℝ → ℝ} {E₀ C p μ₁ μ₂ : ℝ}
    (hH₀ : ∀ E < E₀, H E = 0) (hHloc : LocallyIntegrable H) (hp : 0 ≤ p)
    (hH : ∀ E, |H E| ≤ C * (1 + |E| ^ p)) :
    let f : ℝ → ℝ → ℝ → ℝ := fun T μ E => 1 / (exp ((E - μ) / (kB * T)) + 1)
    let a : ℕ → ℝ := fun n => 2 * (1 - 2 ^ (1 - 2 * (n : ℤ))) * (riemannZeta (2 * n)).re
    (∀ μ, IntegrableOn H (Iic μ) ∧ ∀ T > 0, Integrable fun E => H E * f T μ E) ∧
    ((∃ U, IsOpen U ∧ Icc μ₁ μ₂ ⊆ U ∧ ContDiffOn ℝ 4 H U) →
      (fun q : ℝ × ℝ => (∫ E, H E * f q.1 q.2 E) -
          ((∫ E in Iic q.2, H E) + π ^ 2 / 6 * (kB * q.1) ^ 2 * deriv H q.2))
        =O[𝓝[>] 0 ×ˢ 𝓟 (Icc μ₁ μ₂)] fun q => (kB * q.1) ^ 4) ∧
    (∀ N : ℕ, (∃ U, IsOpen U ∧ Icc μ₁ μ₂ ⊆ U ∧ ContDiffOn ℝ (2 * N : ℕ) H U) →
      (fun q : ℝ × ℝ => (∫ E, H E * f q.1 q.2 E) -
          ((∫ E in Iic q.2, H E) + ∑ n ∈ Finset.Ico 1 N,
            a n * (kB * q.1) ^ (2 * n) * iteratedDeriv (2 * n - 1) H q.2))
        =O[𝓝[>] 0 ×ˢ 𝓟 (Icc μ₁ μ₂)] fun q => (kB * q.1) ^ (2 * N)) ∧
    a 1 = π ^ 2 / 6 ∧ a 2 = 7 * π ^ 4 / 360 := by
  intro f a
  -- `H` grows at most polynomially in the distance from `μ`, so its integrals against the weight
  -- converge on both sides of `μ`.
  have hmeas := hHloc.aestronglyMeasurable
  have hK {μ D τ : ℝ} {q : ℕ} (hτ : 0 < τ) (hD : ∀ y, |H (μ + y)| ≤ D * (1 + |y| ^ q)) :
      IntegrableOn (fun y => H (μ + y) / (exp (y / τ) + 1)) (Ioi 0) ∧
        IntegrableOn (fun y => H (μ - y) / (exp (y / τ) + 1)) (Ioi 0) := by
    refine ⟨integrableOn_div_exp_div_add_one (D := D) (q := q)
      (hmeas.comp_measurePreserving (measurePreserving_add_left volume μ)) (fun y hy => ?_) hτ,
      integrableOn_div_exp_div_add_one (D := D) (q := q)
      (hmeas.comp_measurePreserving (Measure.measurePreserving_sub_left volume μ))
      (fun y hy => ?_) hτ⟩
    · simpa [abs_of_pos hy] using hD y
    · simpa [abs_of_pos hy, sub_eq_add_neg] using hD (-y)
  have ha1 : a 1 = π ^ 2 / 6 := by
    have h : (riemannZeta 2).re = π ^ 2 / 6 := by
      rw [riemannZeta_two, show (π : ℂ) ^ 2 / 6 = ((π ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    simp only [a, Nat.cast_one, mul_one, h]
    norm_num
  have ha2 : a 2 = 7 * π ^ 4 / 360 := by
    have h : (riemannZeta 4).re = π ^ 4 / 90 := by
      rw [riemannZeta_four, show (π : ℂ) ^ 4 / 90 = ((π ^ 4 / 90 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    simp only [a, Nat.cast_ofNat]
    norm_num [h]
    ring
  have hgen (N : ℕ) (hN : ∃ U, IsOpen U ∧ Icc μ₁ μ₂ ⊆ U ∧ ContDiffOn ℝ (2 * N : ℕ) H U) :
      (fun q : ℝ × ℝ => (∫ E, H E * f q.1 q.2 E) -
          ((∫ E in Iic q.2, H E) + ∑ n ∈ Finset.Ico 1 N,
            a n * (kB * q.1) ^ (2 * n) * iteratedDeriv (2 * n - 1) H q.2))
        =O[𝓝[>] 0 ×ˢ 𝓟 (Icc μ₁ μ₂)] fun q => (kB * q.1) ^ (2 * N) := by
    obtain ⟨U, hU, hsub, hCD⟩ := hN
    obtain ⟨D, r, hD, hgr⟩ := exists_abs_add_le hp hH (max |μ₁| |μ₂|)
    replace hgr : ∀ μ ∈ Icc μ₁ μ₂, ∀ y, |H (μ + y)| ≤ D * (1 + |y| ^ r) := fun μ hμ =>
      hgr μ (abs_le_max_abs_abs hμ.1 hμ.2)
    obtain ⟨A, m, hA, hm, hR⟩ := exists_abs_sub_sub_sum_le hD hgr hU hsub hCD
    set c : ℕ → ℝ := fun k => ∫ x in Ioi (0 : ℝ), x ^ k / (exp x + 1)
    have hc (k : ℕ) : 0 ≤ c k := setIntegral_nonneg measurableSet_Ioi fun x hx => by
      have : 0 < x := hx
      positivity
    refine IsBigO.of_bound (A * (c (2 * N - 1) + c m)) ?_
    have hT : ∀ᶠ T in 𝓝[>] (0 : ℝ), 0 < T ∧ kB * T < 1 := by
      filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 hkB)] with T hT
      have h := mul_lt_mul_of_pos_left hT.2 hkB
      rw [mul_inv_cancel₀ hkB.ne'] at h
      exact ⟨hT.1, h⟩
    filter_upwards [hT.prod_mk (mem_principal_self (Icc μ₁ μ₂))] with ⟨T, μ⟩ ⟨⟨hT0, hT1⟩, hμ⟩
    simp only at hT0 hT1 hμ ⊢
    have hτ : 0 < kB * T := mul_pos hkB hT0
    set τ := kB * T
    obtain ⟨h1, h2⟩ := hK hτ (hgr μ hμ)
    have hpowI (k : ℕ) : IntegrableOn (fun y : ℝ => y ^ k / (exp (y / τ) + 1)) (Ioi 0) :=
      integrableOn_div_exp_div_add_one (K := fun y => y ^ k) (D := 1) (q := k) (by fun_prop)
        (fun y hy => by rw [abs_of_pos (by positivity)]; linarith) hτ
    have hterm (n : ℕ) : IntegrableOn (fun y : ℝ => 2 * (((2 * n - 1)! : ℝ)⁻¹ * y ^ (2 * n - 1) *
        iteratedDeriv (2 * n - 1) H μ) / (exp (y / τ) + 1)) (Ioi 0) :=
      ((hpowI (2 * n - 1)).const_mul
        (2 * ((2 * n - 1)! : ℝ)⁻¹ * iteratedDeriv (2 * n - 1) H μ)).congr
        (Eventually.of_forall fun y => by simp only; ring)
    -- The odd Taylor terms integrate to the terms of the expansion.
    have hsum : ∑ n ∈ Finset.Ico 1 N, a n * τ ^ (2 * n) * iteratedDeriv (2 * n - 1) H μ =
        ∫ y in Ioi (0 : ℝ), (∑ n ∈ Finset.Ico 1 N, 2 * (((2 * n - 1)! : ℝ)⁻¹ * y ^ (2 * n - 1) *
          iteratedDeriv (2 * n - 1) H μ)) / (exp (y / τ) + 1) := by
      simp only [Finset.sum_div]
      rw [integral_finsetSum _ fun n _ => hterm n]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Ico.1 hn).1
      have h3 : ∫ y in Ioi (0 : ℝ), 2 * (((2 * n - 1)! : ℝ)⁻¹ * y ^ (2 * n - 1) *
          iteratedDeriv (2 * n - 1) H μ) / (exp (y / τ) + 1) =
          2 * ((2 * n - 1)! : ℝ)⁻¹ * iteratedDeriv (2 * n - 1) H μ *
            ∫ y in Ioi (0 : ℝ), y ^ (2 * n - 1) / (exp (y / τ) + 1) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        ring
      have h4 : (((2 * n - 1 : ℕ) : ℂ) + 1) = 2 * n := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have h5 : -((2 * n - 1 : ℕ) : ℤ) = 1 - 2 * n := by omega
      have h6 : ((2 * n - 1)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      rw [h3, integral_pow_div_exp_div_add_one hτ, integral_pow_div_exp_add_one (by omega), h4, h5,
        show 2 * n - 1 + 1 = 2 * n by omega]
      simp only [a]
      field_simp
    -- So the error is the integral of the Taylor remainder against the weight.
    have herr : (∫ E, H E * f T μ E) - ((∫ E in Iic μ, H E) +
          ∑ n ∈ Finset.Ico 1 N, a n * τ ^ (2 * n) * iteratedDeriv (2 * n - 1) H μ) =
        ∫ y in Ioi (0 : ℝ), (H (μ + y) - H (μ - y) - ∑ n ∈ Finset.Ico 1 N,
          2 * (((2 * n - 1)! : ℝ)⁻¹ * y ^ (2 * n - 1) * iteratedDeriv (2 * n - 1) H μ)) /
            (exp (y / τ) + 1) := by
      rw [← sub_sub, (integrable_and_integral_sub_eq
        (integrableOn_Iic_of_eq_zero hH₀ hHloc μ) h1 h2).2, hsum, ← integral_sub]
      · simp only [sub_div]
      · simp only [sub_div]
        exact h1.sub h2
      · simpa only [Finset.sum_div] using integrable_finsetSum _ fun n _ => hterm n
    rw [herr, Real.norm_of_nonneg (by positivity : 0 ≤ τ ^ (2 * N))]
    have hdom : IntegrableOn (fun y : ℝ => A * (y ^ (2 * N - 1) / (exp (y / τ) + 1) +
        y ^ m / (exp (y / τ) + 1))) (Ioi 0) := ((hpowI _).add (hpowI _)).const_mul A
    refine (norm_integral_le_of_norm_le hdom ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have : 0 < exp (y / τ) + 1 := by positivity
      rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg this.le, ← add_div, ← mul_div_assoc]
      gcongr
      exact hR μ hμ y hy
    · rw [integral_const_mul, integral_add (hpowI _) (hpowI _), integral_pow_div_exp_div_add_one hτ,
        integral_pow_div_exp_div_add_one hτ, mul_assoc]
      have h3 : τ ^ (2 * N - 1 + 1) ≤ τ ^ (2 * N) :=
        pow_le_pow_of_le_one hτ.le hT1.le (by omega)
      have h4 : τ ^ (m + 1) ≤ τ ^ (2 * N) := pow_le_pow_of_le_one hτ.le hT1.le hm
      refine mul_le_mul_of_nonneg_left ?_ hA
      have h5 := mul_le_mul_of_nonneg_right h3 (hc (2 * N - 1))
      have h6 := mul_le_mul_of_nonneg_right h4 (hc m)
      linarith
  refine ⟨fun μ => ⟨integrableOn_Iic_of_eq_zero hH₀ hHloc μ, fun T hT => ?_⟩, fun h => ?_, hgen,
    ha1, ha2⟩
  · obtain ⟨D, r, -, hgr⟩ := exists_abs_add_le hp hH |μ|
    obtain ⟨h1, h2⟩ := hK (mul_pos hkB hT) (hgr μ le_rfl)
    exact (integrable_and_integral_sub_eq (integrableOn_Iic_of_eq_zero hH₀ hHloc μ) h1 h2).1
  · simpa [ha1, iteratedDeriv_one] using hgen 2 (by exact_mod_cast h)

end PhyslibExt.StatisticalMechanics
