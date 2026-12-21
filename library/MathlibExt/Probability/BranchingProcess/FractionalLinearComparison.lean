/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.FractionalLinearBounds
public import MathlibExt.Probability.Percolation.TreePercolation
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Comparison theorems for fractional-linear bounds

Bürger's basic result (`law_real_zero_mem_Icc_of_fracLinearMatch_le`) bounds the probabilities
`P⁽ⁿ⁾ = P(Z_n = 0)` of extinction by generation `n` of a Galton–Watson process once the
fractional-linear function `φ_FL = fracLinearMatch q γ`, matched to the offspring generating
function `φ` at the extinction probability `q` (value `q`, slope `γ = φ'(q)`), lies below `φ` on
`[0, q]`. This file proves that comparison, and so the bounds, for Poisson, binomial and
negative-binomial offspring, and characterizes the offspring laws on `{0, 1, 2, 3}` for which it
holds.

## Main definitions

* `fracLinearThreshold p₂ p₃`: Bürger's threshold `p₀⁽ʳ⁾` for offspring laws on `{0, 1, 2, 3}`.

## Main results

* `fracLinearMatch_le_pgf_poissonMeasure`, `law_real_zero_mem_Icc_poissonMeasure`: Poisson
  offspring with mean `m > 1` (Theorem 4.1 and Corollary 4.2): `φ_FL ≤ φ` on `[0, 1]`, with
  equality only at `q` and `1`, and the bounds hold for every `n`.
* `fracLinearMatch_le_pgf_binomial`, `law_real_zero_mem_Icc_binomial`: binomial offspring
  `Bin(k, p)` with `k ≥ 2`, `k p > 1` and `p < 1` (Theorem 4.4, Corollary 4.5): `q = ξ ^ k` with
  `p = (1 - ξ) / (1 - ξ ^ k)`, and `φ_FL ≤ φ` on `[0, 1]`, with equality iff `x = q` or `x = 1`.
* `fracLinearMatch_le_pgf_negBinomialMeasure`, `law_real_zero_mem_Icc_negBinomialMeasure`:
  negative-binomial offspring with natural size `r ≥ 2` and mean `μ > 1` (Theorem 4.6,
  Corollary 4.7): with `p = r / (r + μ)`, `q = ζ ^ r` and `p = ζ (1 - ζ ^ r) / (1 - ζ ^ (r + 1))`,
  and `φ_FL ≤ φ` on `[0, q]`, with equality iff `x = q`.
* `fracLinearMatch_le_iff_of_support_subset`: offspring laws on `{0, 1, 2, 3}` with `p₀, p₃ > 0`
  and mean `> 1` (Theorem 4.11 and Corollary 4.12(1)): the lower bound holds for every `n`, and
  the comparison holds on `[0, q]`, and on `[0, 1]`, each iff `p₀⁽ʳ⁾ ≤ p₀`.

## Implementation notes

For every comparison we write `φ x - φ_FL x = E(x) / D(x)` with
`D(x) = (1 - γ) (1 - x) + γ (1 - q) > 0` and `E(x) = (φ x - q) D(x) - γ (1 - q) (x - q)`
(`sub_fracLinearMatch_eq`), and find the sign of `E`.

* Binomial and negative-binomial offspring: with `ξ = 1 - p + p q` and `u = (1 - p + p x) / ξ`,
  respectively `ζ = p / (1 - (1 - p) q)` and `s = p / (1 - (1 - p) x) / ζ`,
  `E(x) = q (1 - u ξ) (u - 1) C(u)`, respectively `s E(x) = q (1 - s ζ) (s - 1) C(s)`, where
  `C(u) = (∑_{i<k} u^i)(∑_{j<k} ξ^j) - k ∑_{i<k} (u ξ)^i` (for negative-binomial offspring, `C(s)`
  takes `r` and `ζ` in place of `k` and `ξ`). Chebyshev's sum inequality gives
  `(u - 1) C(u) ≥ 0`, since `2 (u - 1) C(u) = ∑_{i,j<k} (u - 1)(u^i - u^j)(ξ^j - ξ^i)` and every
  term is nonnegative. This replaces the coefficient expansions of Bürger's Appendices A and B.
* Poisson offspring: `h x = m (x - 1) - log φ_FL x` vanishes at `q` and `1` with `h' q = 0`, and
  `h'` has the sign of a concave quadratic; Rolle's theorem places its second root in `(q, 1)`.
  This replaces the Lambert-function inequalities (Lemma 4.3) and the third-derivative argument of
  Bürger's proof.
* At most three offspring: Bürger's factorization (C.4) of `φ - φ_FL` reduces the sign of `E` to
  that of a linear function of `x`. Bürger's condition (4.53) also asks for `p₀ < 1 - p₂ - p₃`,
  that is `p₁ > 0`; the characterization here holds without it, laws with `p₁ = 0` included.

## References

* R. Bürger, *Bounds for survival probabilities in supercritical Galton–Watson processes and
  applications to population genetics*, J. Math. Biol. 92 (2026), article 40, Section 4 and
  Appendices A–C.
-/

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Probability.GaltonWatson

/-! ### The reduction to the sign of `E` -/

/-- For `q < 1`, `0 < γ < 1` and `x ≤ 1`, the denominator
`D(x) = (1 - γ) (1 - x) + γ (1 - q)` is positive. -/
private lemma fracLinearDen_pos {q γ x : ℝ} (hq1 : q < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hx : x ≤ 1) : 0 < (1 - γ) * (1 - x) + γ * (1 - q) := by
  have h1 : 0 ≤ (1 - γ) * (1 - x) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 < γ * (1 - q) := mul_pos hγ0 (by linarith)
  linarith

/-- For `0 ≤ q < 1`, `0 < γ < 1` and `x ≤ 1`, `y - φ_FL x = E / D`, where
`φ_FL = fracLinearMatch q γ`, `D = (1 - γ) (1 - x) + γ (1 - q)` and
`E = (y - q) D - γ (1 - q) (x - q)`. -/
private lemma sub_fracLinearMatch_eq {q γ x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hx : x ≤ 1) :
    y - fracLinearMatch q γ x =
      ((y - q) * ((1 - γ) * (1 - x) + γ * (1 - q)) - γ * (1 - q) * (x - q)) /
        ((1 - γ) * (1 - x) + γ * (1 - q)) := by
  have hD := fracLinearDen_pos hq1 hγ0 hγ1 hx
  have hqγ : 1 - q * γ ≠ 0 := by nlinarith
  rw [fracLinearMatch_eq hqγ hD.ne']
  generalize (1 - γ) * (1 - x) + γ * (1 - q) = D at hD ⊢
  field_simp
  ring

/-- For `0 ≤ q < 1`, `0 < γ < 1` and `x ≤ 1`, `φ_FL x ≤ y` iff `0 ≤ E`, with `φ_FL` and `E` as in
`sub_fracLinearMatch_eq`. -/
private lemma fracLinearMatch_le_iff {q γ x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hx : x ≤ 1) :
    fracLinearMatch q γ x ≤ y ↔
      0 ≤ (y - q) * ((1 - γ) * (1 - x) + γ * (1 - q)) - γ * (1 - q) * (x - q) := by
  rw [← sub_nonneg, sub_fracLinearMatch_eq hq0 hq1 hγ0 hγ1 hx,
    le_div_iff₀ (fracLinearDen_pos hq1 hγ0 hγ1 hx), zero_mul]

/-- For `0 ≤ q < 1`, `0 < γ < 1` and `x ≤ 1`, `φ_FL x = y` iff `E = 0`, with `φ_FL` and `E` as in
`sub_fracLinearMatch_eq`. -/
private lemma fracLinearMatch_eq_iff {q γ x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hx : x ≤ 1) :
    fracLinearMatch q γ x = y ↔
      (y - q) * ((1 - γ) * (1 - x) + γ * (1 - q)) - γ * (1 - q) * (x - q) = 0 := by
  rw [eq_comm, ← sub_eq_zero, sub_fracLinearMatch_eq hq0 hq1 hγ0 hγ1 hx,
    div_eq_zero_iff, or_iff_left (fracLinearDen_pos hq1 hγ0 hγ1 hx).ne']

/-! ### Chebyshev's sum inequality for geometric sequences -/

/-- `(u - 1) (u ^ i - u ^ j) ≥ 0` for `u > 0` and `j ≤ i`. -/
private lemma sub_one_mul_pow_sub_pow_nonneg {u : ℝ} (hu : 0 < u) {i j : ℕ} (hji : j ≤ i) :
    0 ≤ (u - 1) * (u ^ i - u ^ j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hji
  have hgeom := geom_sum_mul u m
  have h : (u - 1) * (u ^ (j + m) - u ^ j) =
      u ^ j * ((u - 1) ^ 2 * ∑ l ∈ Finset.range m, u ^ l) := by
    rw [pow_add]
    linear_combination (-(u ^ j * (u - 1))) * hgeom
  rw [h]
  exact mul_nonneg (pow_nonneg hu.le _)
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun l _ => pow_nonneg hu.le l))

/-- Every term `(u - 1) (u ^ i - u ^ j) (ξ ^ j - ξ ^ i)` is nonnegative for `u > 0` and
`0 ≤ ξ ≤ 1`. -/
private lemma chebyshev_term_nonneg {u ξ : ℝ} (hu : 0 < u) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (i j : ℕ) :
    0 ≤ (u - 1) * (u ^ i - u ^ j) * (ξ ^ j - ξ ^ i) := by
  rcases le_total j i with hji | hij
  · exact mul_nonneg (sub_one_mul_pow_sub_pow_nonneg hu hji)
      (sub_nonneg.2 (pow_le_pow_of_le_one hξ0 hξ1 hji))
  · have h1 := sub_one_mul_pow_sub_pow_nonneg hu hij
    have h2 : ξ ^ j - ξ ^ i ≤ 0 := sub_nonpos.2 (pow_le_pow_of_le_one hξ0 hξ1 hij)
    have : (u - 1) * (u ^ i - u ^ j) * (ξ ^ j - ξ ^ i) =
        ((u - 1) * (u ^ j - u ^ i)) * (-(ξ ^ j - ξ ^ i)) := by ring
    rw [this]
    exact mul_nonneg h1 (by linarith)

/-- The Chebyshev expression `C(u) = (∑_{i<k} u^i)(∑_{j<k} ξ^j) - k ∑_{i<k} (u ξ)^i`. -/
private noncomputable def chebyshevGap (k : ℕ) (u ξ : ℝ) : ℝ :=
  (∑ i ∈ Finset.range k, u ^ i) * (∑ j ∈ Finset.range k, ξ ^ j) -
    k * ∑ i ∈ Finset.range k, (u * ξ) ^ i

private lemma two_mul_chebyshevGap (k : ℕ) (u ξ : ℝ) :
    2 * ((u - 1) * chebyshevGap k u ξ) = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
      (u - 1) * (u ^ i - u ^ j) * (ξ ^ j - ξ ^ i) := by
  have hX : chebyshevGap k u ξ =
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, u ^ i * (ξ ^ j - ξ ^ i) := by
    have h1 : (∑ i ∈ Finset.range k, u ^ i) * (∑ j ∈ Finset.range k, ξ ^ j) =
        ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, u ^ i * ξ ^ j := Finset.sum_mul_sum _ _ _ _
    have h2 : (k : ℝ) * ∑ i ∈ Finset.range k, (u * ξ) ^ i =
        ∑ i ∈ Finset.range k, ∑ _j ∈ Finset.range k, u ^ i * ξ ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow]
    rw [chebyshevGap, h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsym : ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, u ^ i * (ξ ^ j - ξ ^ i) =
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, u ^ j * (ξ ^ i - ξ ^ j) :=
    Finset.sum_comm
  rw [hX, two_mul]
  nth_rewrite 2 [hsym]
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Chebyshev's sum inequality for geometric sequences.** For `u > 0` and `0 ≤ ξ ≤ 1`,
`(u - 1) C(u) ≥ 0`. -/
private lemma chebyshevGap_nonneg (k : ℕ) {u ξ : ℝ} (hu : 0 < u) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    0 ≤ (u - 1) * chebyshevGap k u ξ := by
  have h := two_mul_chebyshevGap k u ξ
  have : 0 ≤ 2 * ((u - 1) * chebyshevGap k u ξ) := by
    rw [h]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      chebyshev_term_nonneg hu hξ0 hξ1 i j
  linarith

/-- The strict form: for `k ≥ 2`, `u > 0`, `u ≠ 1` and `0 ≤ ξ < 1`, `(u - 1) C(u) > 0`. -/
private lemma chebyshevGap_pos {k : ℕ} (hk : 2 ≤ k) {u ξ : ℝ} (hu : 0 < u) (hu1 : u ≠ 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) : 0 < (u - 1) * chebyshevGap k u ξ := by
  have h := two_mul_chebyshevGap k u ξ
  have hpos : 0 < 2 * ((u - 1) * chebyshevGap k u ξ) := by
    rw [h]
    have h1 : 1 ∈ Finset.range k := Finset.mem_range.2 (by omega)
    have h0 : 0 ∈ Finset.range k := Finset.mem_range.2 (by omega)
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ =>
      chebyshev_term_nonneg hu hξ0 hξ1.le i j) ⟨1, h1, ?_⟩
    refine Finset.sum_pos' (fun j _ => chebyshev_term_nonneg hu hξ0 hξ1.le 1 j) ⟨0, h0, ?_⟩
    have : (u - 1) * (u ^ 1 - u ^ 0) * (ξ ^ 0 - ξ ^ 1) = (u - 1) ^ 2 * (1 - ξ) := by ring
    rw [this]
    exact mul_pos (sq_pos_iff.2 (sub_ne_zero.2 hu1)) (by linarith)
  linarith

/-! ### Binomial offspring -/

section Binomial

variable {k : ℕ} {p ξ x : ℝ}

/-- The key identity for binomial offspring: for `k ≥ 1`, `p ≠ 0` and `ξ ^ k ≠ 1`, with
`p (1 - ξ ^ k) = 1 - ξ`, `q = ξ ^ k`, `γ = k p ξ ^ (k - 1)` and `1 - p + p x = u ξ`,
`E(x) = q (1 - u ξ) (u - 1) C(u)`. -/
private lemma binomial_key (hk : 1 ≤ k) {u : ℝ} (hp : p ≠ 0) (hξ : ξ ^ k ≠ 1)
    (hpξ : p * (1 - ξ ^ k) = 1 - ξ) (hx : 1 - p + p * x = u * ξ) :
    ((u * ξ) ^ k - ξ ^ k) * ((1 - k * p * ξ ^ (k - 1)) * (1 - x) +
        k * p * ξ ^ (k - 1) * (1 - ξ ^ k)) - k * p * ξ ^ (k - 1) * (1 - ξ ^ k) * (x - ξ ^ k) =
      ξ ^ k * (1 - u * ξ) * ((u - 1) * chebyshevGap k u ξ) := by
  set X := ξ ^ k with hX
  set U := u ^ k with hU
  set Y := ξ ^ (k - 1) with hY
  have hYξ : Y * ξ = X := by rw [hY, hX, ← pow_succ, Nat.sub_add_cancel hk]
  have hSu := geom_sum_mul u k
  have hSw := geom_sum_mul (u * ξ) k
  have hSξ := geom_sum_mul ξ k
  set Su := ∑ i ∈ Finset.range k, u ^ i
  set Sw := ∑ i ∈ Finset.range k, (u * ξ) ^ i
  set Sξ := ∑ i ∈ Finset.range k, ξ ^ i
  have hUX : (u * ξ) ^ k = U * X := by rw [mul_pow]
  rw [hUX] at hSw ⊢
  have hX1 : 1 - X ≠ 0 := sub_ne_zero.2 (Ne.symm hξ)
  have hSξp : Sξ * p = 1 := by
    have : (1 - X) * (Sξ * p - 1) = 0 := by linear_combination Sξ * hpξ - hSξ
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hX1
    · linarith
  have hpD : p * ((1 - k * p * Y) * (1 - x) + k * p * Y * (1 - X)) =
      (1 - k * p * Y) * (1 - u * ξ) + k * p * Y * (1 - ξ) := by
    linear_combination (-(1 - k * p * Y)) * hx + (k * p * Y) * hpξ
  have hpx : p * (x - X) = ξ * (u - 1) := by linear_combination hx + hpξ
  refine mul_left_cancel₀ hp ?_
  have hL : p * ((U * X - X) * ((1 - k * p * Y) * (1 - x) + k * p * Y * (1 - X)) -
      k * p * Y * (1 - X) * (x - X)) =
      X * (U - 1) * (1 - u * ξ) - k * p * X * (u - 1) * (1 - U * X) := by
    rw [mul_sub, show p * ((U * X - X) * ((1 - k * p * Y) * (1 - x) + k * p * Y * (1 - X))) =
      (U * X - X) * (p * ((1 - k * p * Y) * (1 - x) + k * p * Y * (1 - X))) by ring, hpD,
      show p * (k * p * Y * (1 - X) * (x - X)) = k * p * Y * (1 - X) * (p * (x - X)) by ring, hpx]
    linear_combination (X * (U - 1) * k * p * (u - 1) - k * p * (1 - X) * (u - 1)) * hYξ
  have hR : p * (X * (1 - u * ξ) * ((u - 1) * chebyshevGap k u ξ)) =
      X * (U - 1) * (1 - u * ξ) - k * p * X * (u - 1) * (1 - U * X) := by
    simp only [chebyshevGap]
    rw [hUX] at *
    linear_combination (X * (1 - u * ξ) * (u - 1) * Su) * hSξp + (X * (1 - u * ξ)) * hSu +
      (k * p * X * (u - 1)) * hSw
  rw [hL, hR]

/-- The extinction probability of a supercritical binomial process with `p < 1` lies in
`(0, 1)`. -/
private lemma extinctionProb_binomial_mem_Ioo {p : unitInterval} (hp1 : (p : ℝ) < 1)
    (hkp : 1 < k * (p : ℝ)) : extinctionProb (binomial k p) ∈ Ioo 0 1 := by
  have hsurv := StatMech.Percolation.survivalProb_pos_of_supercritical k p.2.2 hkp
  rw [StatMech.Percolation.survivalProb_eq_one_sub_galtonWatson_extinctionProb] at hsurv
  refine ⟨?_, by linarith⟩
  have h1 : (law (binomial k p) 1).real {0} ≤ extinctionProb (binomial k p) :=
    le_ciSup (f := fun n => (law (binomial k p) n).real {0})
      ⟨1, by rintro _ ⟨j, rfl⟩; exact measureReal_le_one⟩ 1
  rw [law_real_zero, Function.iterate_one, StatMech.Percolation.pgf_binomial_eq_treeGF,
    StatMech.Percolation.treeGF, mul_zero, add_zero] at h1
  exact lt_of_lt_of_le (pow_pos (by linarith) k) h1

/-- **Fractional-linear comparison for binomial offspring** (Bürger 2026, Theorem 4.4, with the
parametrization (4.16)–(4.17)). Let `k ≥ 2` and let `p ∈ [0, 1]` satisfy `k p > 1` and `p < 1`,
and let `q` be the extinction probability of the Galton–Watson process with offspring law
`Bin(k, p)` (Mathlib's `binomial k p`), whose generating function is `φ x = (1 - p + p x) ^ k`.
Then `q = ξ ^ k` for some `ξ ∈ (0, 1)` with `p = (1 - ξ) / (1 - ξ ^ k)`, and the fractional-linear
function `φ_FL = fracLinearMatch q γ` with value `q` and slope `γ = extinctionRate (binomial k p)`
at `q` satisfies `φ_FL x ≤ φ x` for every `x ∈ [0, 1]`, with equality iff `x = q` or `x = 1`. -/
theorem fracLinearMatch_le_pgf_binomial (hk : 2 ≤ k) {p : unitInterval} (hp1 : (p : ℝ) < 1)
    (hkp : 1 < k * (p : ℝ)) :
    (∃ ξ ∈ Ioo (0 : ℝ) 1, extinctionProb (binomial k p) = ξ ^ k ∧
      (p : ℝ) = (1 - ξ) / (1 - ξ ^ k)) ∧
    ∀ x ∈ Icc (0 : ℝ) 1,
      fracLinearMatch (extinctionProb (binomial k p)) (extinctionRate (binomial k p)) x ≤
        pgf id (binomial k p) x ∧
      (fracLinearMatch (extinctionProb (binomial k p)) (extinctionRate (binomial k p)) x =
        pgf id (binomial k p) x ↔ x = extinctionProb (binomial k p) ∨ x = 1) := by
  set ν := binomial k p with hν
  set P : ℝ := (p : ℝ) with hP
  have hP0 : 0 < P := by
    by_contra h
    have : P = 0 := le_antisymm (not_lt.1 h) p.2.1
    rw [this, mul_zero] at hkp
    linarith
  have hpgf : pgf id ν = StatMech.Percolation.treeGF k P :=
    funext (StatMech.Percolation.pgf_binomial_eq_treeGF k p)
  obtain ⟨hq0, hq1⟩ := extinctionProb_binomial_mem_Ioo hp1 hkp
  set q := extinctionProb ν with hq
  obtain ⟨hγ0, hγ1⟩ := extinctionRate_mem_Ioo hq0 hq1
  have hfix : (1 - P + P * q) ^ k = q := by
    have h := (isLeast_extinctionProb ν).1.2
    rwa [hpgf] at h
  set ξ := 1 - P + P * q with hξ
  have hξ0 : 0 < ξ := by nlinarith
  have hξ1 : ξ < 1 := by nlinarith
  have hpξ : P * (1 - ξ ^ k) = 1 - ξ := by rw [hfix, hξ]; ring
  have hγ : extinctionRate ν = k * P * ξ ^ (k - 1) := by
    rw [extinctionRate, ← hq, hpgf, (StatMech.Percolation.treeGF_hasDerivAt k P q).deriv]
    ring
  refine ⟨⟨ξ, ⟨hξ0, hξ1⟩, hfix.symm, ?_⟩, fun x hx => ?_⟩
  · rw [eq_div_iff (by rw [hfix]; linarith), hpξ]
  -- the sign of `E(x)`
  set u := (1 - P + P * x) / ξ with hu
  have hux : 1 - P + P * x = u * ξ := (div_mul_cancel₀ _ hξ0.ne').symm
  have hu0 : 0 < u := div_pos (by nlinarith [hx.1]) hξ0
  have hkey := binomial_key (by omega : 1 ≤ k) hP0.ne' (by rw [hfix]; exact hq1.ne) hpξ hux
  rw [hfix] at hkey
  have hφx : pgf id ν x = (u * ξ) ^ k := by rw [hpgf, StatMech.Percolation.treeGF, hux]
  have h1w : 1 - u * ξ = P * (1 - x) := by rw [← hux]; ring
  rw [hφx, fracLinearMatch_le_iff hq0.le hq1 hγ0 hγ1 hx.2,
    fracLinearMatch_eq_iff hq0.le hq1 hγ0 hγ1 hx.2, hγ, hkey, h1w]
  refine ⟨mul_nonneg (mul_nonneg hq0.le (mul_nonneg hP0.le (by linarith [hx.2])))
    (chebyshevGap_nonneg k hu0 hξ0.le hξ1.le), ?_⟩
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hq0.ne'
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h hP0.ne'
        · right; linarith
    · left
      by_contra hxq
      have hu1 : u ≠ 1 := by
        intro hu1
        apply hxq
        rw [hu1, one_mul] at hux
        have : P * x = P * q := by linarith [hux, hξ]
        exact mul_left_cancel₀ hP0.ne' this
      exact (chebyshevGap_pos hk hu0 hu1 hξ0.le hξ1).ne' h
  · rintro (rfl | rfl)
    · have hu1 : u = 1 := by
        rw [hu, div_eq_one_iff_eq hξ0.ne']
      rw [hu1]
      ring
    · ring

/-- **Fractional-linear bounds for binomial offspring** (Bürger 2026, Corollary 4.5). For
`k ≥ 2` and `p ∈ [0, 1]` with `k p > 1` and `p < 1`, the probability `P⁽ⁿ⁾` of extinction by
generation `n` of the Galton–Watson process with offspring law `Bin(k, p)` satisfies the bounds of
`law_real_zero_mem_Icc_of_fracLinearMatch_le`. -/
theorem law_real_zero_mem_Icc_binomial (hk : 2 ≤ k) {p : unitInterval} (hp1 : (p : ℝ) < 1)
    (hkp : 1 < k * (p : ℝ)) (n : ℕ) :
    (law (binomial k p) n).real {0} ∈ Icc (extinctionProb (binomial k p) *
        (1 - extinctionRate (binomial k p) ^ n) /
        (1 - extinctionRate (binomial k p) ^ n * extinctionProb (binomial k p)))
        (extinctionProb (binomial k p)) ∧
      1 - (law (binomial k p) n).real {0} ∈ Icc (1 - extinctionProb (binomial k p))
        ((1 - extinctionProb (binomial k p)) /
          (1 - extinctionRate (binomial k p) ^ n * (1 - (1 - extinctionProb (binomial k p))))) :=
  have hq := extinctionProb_binomial_mem_Ioo (k := k) hp1 hkp
  law_real_zero_mem_Icc_of_fracLinearMatch_le hq.1 hq.2 (fun x hx =>
    ((fracLinearMatch_le_pgf_binomial hk hp1 hkp).2 x ⟨hx.1, hx.2.trans hq.2.le⟩).1) n

end Binomial

/-! ### Negative-binomial offspring -/

section NegativeBinomial

/-- The key identity for negative-binomial offspring: for `p ≠ 1`, `ζ ≠ 0` and `ζ ≠ 1`, with
`s ζ (1 - (1 - p) x) = p`, `ζ (1 - (1 - p) ζ ^ r) = p` (so `q = ζ ^ r` is the fixed point) and
`G p = r (1 - p) ζ ζ ^ r` (`G` the slope at `q`), `s E(x) = q (1 - s ζ) (s - 1) C(s)`, where `E`
is taken with `γ = G`. -/
private lemma negBinomial_key {r : ℕ} {p ζ x s G : ℝ} (hp1 : 1 - p ≠ 0) (hζ : ζ ≠ 0)
    (hζ1 : ζ ≠ 1) (hz : s * ζ * (1 - (1 - p) * x) = p) (hzq : ζ * (1 - (1 - p) * ζ ^ r) = p)
    (hG : G * p = r * (1 - p) * ζ * ζ ^ r) :
    s * (((s * ζ) ^ r - ζ ^ r) * ((1 - G) * (1 - x) + G * (1 - ζ ^ r)) -
        G * (1 - ζ ^ r) * (x - ζ ^ r)) =
      ζ ^ r * (1 - s * ζ) * ((s - 1) * chebyshevGap r s ζ) := by
  set X := ζ ^ r with hX
  set U := s ^ r with hU
  have hSu := geom_sum_mul s r
  have hSw := geom_sum_mul (s * ζ) r
  have hSζ := geom_sum_mul ζ r
  set Su := ∑ i ∈ Finset.range r, s ^ i
  set Sw := ∑ i ∈ Finset.range r, (s * ζ) ^ i
  set Sζ := ∑ i ∈ Finset.range r, ζ ^ i
  have hUX : (s * ζ) ^ r = U * X := by rw [mul_pow]
  rw [hUX] at hSw ⊢
  have h1 : (1 - p) * s * ζ * (x - X) = p * (s - 1) := by
    linear_combination (-1 : ℝ) * hz + s * hzq
  have h2 : (1 - p) * s * ζ * (1 - x) = p * (1 - s * ζ) := by linear_combination hz
  have h3 : (1 - p) * ζ * (1 - X) = p * (1 - ζ) := by linear_combination hzq
  have hSζp : (1 - p) * ζ * Sζ = p := by
    have : (1 - ζ) * ((1 - p) * ζ * Sζ - p) = 0 := by
      linear_combination (-((1 - p) * ζ)) * hSζ + h3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (by linarith : ζ = 1) hζ1
    · linarith
  refine mul_left_cancel₀ (mul_ne_zero hp1 hζ) ?_
  have hL : (1 - p) * ζ * (s * ((U * X - X) * ((1 - G) * (1 - x) + G * (1 - X)) -
      G * (1 - X) * (x - X))) =
      p * (X * (U - 1) * (1 - s * ζ) - G * (s - 1) * (1 - U * X)) := by
    linear_combination (U * X - X) * (1 - G) * h2 + (U * X - X) * G * s * h3 - G * (1 - X) * h1
  have hR : (1 - p) * ζ * (X * (1 - s * ζ) * ((s - 1) * chebyshevGap r s ζ)) =
      p * (X * (U - 1) * (1 - s * ζ) - G * (s - 1) * (1 - U * X)) := by
    simp only [chebyshevGap]
    rw [hUX] at *
    linear_combination (X * (1 - s * ζ) * (1 - p) * ζ * Sζ) * hSu +
      (X * (1 - s * ζ) * (U - 1)) * hSζp + (r * (1 - p) * ζ * X * (s - 1)) * hSw +
      ((s - 1) * (1 - U * X)) * hG
  rw [hL, hR]

/-- For `r > 0` and `μ ≥ 0`, the generating function of the negative binomial law
`negBinomialMeasure r μ` on `[-1, 1]` is `(p / (1 - (1 - p) x)) ^ r` with `p = r / (r + μ)`. -/
private lemma pgf_negBinomialMeasure {r μ : ℝ} (hr : 0 < r) (hμ : 0 ≤ μ) {x : ℝ}
    (hx : |x| ≤ 1) :
    pgf id (negBinomialMeasure r μ) x = (r / (r + μ) / (1 - (1 - r / (r + μ)) * x)) ^ r := by
  have : IsProbabilityMeasure (negBinomialMeasure r μ) :=
    isProbabilityMeasure_negBinomialMeasure hr hμ
  have hp : 0 < r / (r + μ) := div_pos hr (by linarith)
  have hp1 : r / (r + μ) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  rw [pgf_eq_tsum id _ measurable_id hx, ← (hasSum_negBinomialPMF_mul_pow hp hp1 hx).tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [id_eq, Set.ofPred_eq_eq_singleton]
  rw [negBinomialMeasure_real_singleton hr hμ, negBinomialReal_eq_negBinomialPMF hr hμ, mul_comm]

/-- For `θ > 0` and `μ ≥ 0`, the mean of the negative binomial law `negBinomialMeasure θ μ` is
`μ`. -/
private lemma mean_negBinomialMeasure {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    mean (negBinomialMeasure θ μ) = ENNReal.ofReal μ := by
  rw [mean, negBinomialMeasure, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac]
  have hm := hasSum_mul_negBinomialReal hθ hμ
  have h2 : ENNReal.ofReal μ = ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * negBinomialReal θ μ k) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg (Nat.cast_nonneg k) (negBinomialReal_nonneg hθ hμ k)) hm.summable,
      hm.tsum_eq]
  rw [h2]
  refine tsum_congr fun k => ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast, mul_comm, smul_eq_mul]

/-- The extinction probability of the negative binomial law with natural size `r ≥ 1` and mean
`μ > 1` lies in `(0, 1)`. -/
private lemma extinctionProb_negBinomialMeasure_mem_Ioo {r : ℕ} (hr : 1 ≤ r) {μ : ℝ}
    (hμ : 1 < μ) : extinctionProb (negBinomialMeasure r μ) ∈ Ioo 0 1 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have : IsProbabilityMeasure (negBinomialMeasure r μ) :=
    isProbabilityMeasure_negBinomialMeasure hr0 (by linarith)
  have hp : 0 < (r : ℝ) / (r + μ) := div_pos hr0 (by linarith)
  have hNB0 : 0 < negBinomialReal r μ 0 := by
    rw [negBinomialReal_zero, Real.rpow_natCast]; exact pow_pos hp r
  constructor
  · have h1 : (law (negBinomialMeasure r μ) 1).real {0} ≤ extinctionProb (negBinomialMeasure r μ) :=
      le_ciSup (f := fun n => (law (negBinomialMeasure r μ) n).real {0})
        ⟨1, by rintro _ ⟨j, rfl⟩; exact measureReal_le_one⟩ 1
    rw [law_real_zero, Function.iterate_one, pgf_zero id _ measurable_id] at h1
    have h0 : (negBinomialMeasure r μ).real {ω | id ω = 0} = negBinomialReal r μ 0 := by
      simp only [id_eq, Set.ofPred_eq_eq_singleton]
      exact negBinomialMeasure_real_singleton hr0 (by linarith) 0
    rw [h0] at h1
    linarith
  · have hne1 : negBinomialMeasure r μ {1} ≠ 1 := by
      have hsum := hasSum_negBinomialReal hr0 (by linarith : (0 : ℝ) ≤ μ)
      have hle := sum_le_hasSum (s := {0, 1}) (fun k _ => negBinomialReal_nonneg hr0
        (by linarith) k) hsum
      rw [Finset.sum_pair (by norm_num)] at hle
      rw [negBinomialMeasure_singleton]
      intro h
      have : negBinomialReal r μ 1 = 1 := by
        have h' := congrArg ENNReal.toReal h
        rwa [ENNReal.toReal_ofReal (negBinomialReal_nonneg hr0 (by linarith) 1),
          ENNReal.toReal_one] at h'
      linarith
    have hq := (extinctionProb_eq_one_iff (negBinomialMeasure r μ) hne1).not.2
      (by rw [mean_negBinomialMeasure hr0 (by linarith), ENNReal.ofReal_le_one]; linarith)
    exact lt_of_le_of_ne ((isLeast_extinctionProb _).1.1.2) hq

/-- **Fractional-linear comparison for negative-binomial offspring** (Bürger 2026, Theorem 4.6,
with the parametrization (4.22)–(4.23)). Let `r ≥ 2` be a natural number and `μ > 1`, and let
`q` be the extinction probability of the Galton–Watson process whose offspring law is the negative
binomial law `negBinomialMeasure r μ` with size `r` and mean `μ` (`mean_negBinomialMeasure`); on
`[-1, 1]` its generating function is `φ x = (p / (1 - (1 - p) x)) ^ r` with `p = r / (r + μ)`
(`pgf_negBinomialMeasure`), so that `μ = r (1 - p) / p`. Then `q = ζ ^ r` for some `ζ ∈ (0, 1)`
with `p = ζ (1 - ζ ^ r) / (1 - ζ ^ (r + 1))`, and the fractional-linear function
`φ_FL = fracLinearMatch q γ` with value `q` and slope `γ = extinctionRate (negBinomialMeasure r μ)`
at `q` satisfies `φ_FL x ≤ φ x` for every `x ∈ [0, q]`, with equality iff `x = q`. -/
theorem fracLinearMatch_le_pgf_negBinomialMeasure {r : ℕ} (hr : 2 ≤ r) {μ : ℝ} (hμ : 1 < μ) :
    (∃ ζ ∈ Ioo (0 : ℝ) 1, extinctionProb (negBinomialMeasure r μ) = ζ ^ r ∧
      (r : ℝ) / (r + μ) = ζ * (1 - ζ ^ r) / (1 - ζ ^ (r + 1))) ∧
    ∀ x ∈ Icc 0 (extinctionProb (negBinomialMeasure r μ)),
      fracLinearMatch (extinctionProb (negBinomialMeasure r μ))
          (extinctionRate (negBinomialMeasure r μ)) x ≤ pgf id (negBinomialMeasure r μ) x ∧
      (fracLinearMatch (extinctionProb (negBinomialMeasure r μ))
          (extinctionRate (negBinomialMeasure r μ)) x = pgf id (negBinomialMeasure r μ) x ↔
        x = extinctionProb (negBinomialMeasure r μ)) := by
  set ν := negBinomialMeasure r μ with hν
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_negBinomialMeasure hr0 (by linarith)
  set p : ℝ := r / (r + μ) with hpdef
  have hp0 : 0 < p := div_pos hr0 (by linarith)
  have hp1 : p < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hφ : ∀ x, |x| ≤ 1 → pgf id ν x = (p / (1 - (1 - p) * x)) ^ r := fun x hx => by
    rw [hν, pgf_negBinomialMeasure hr0 (by linarith) hx, Real.rpow_natCast]
  obtain ⟨hq0, hq1⟩ := extinctionProb_negBinomialMeasure_mem_Ioo (by omega : 1 ≤ r) hμ
  set q := extinctionProb ν with hq
  obtain ⟨hγ0, hγ1⟩ := extinctionRate_mem_Ioo hq0 hq1
  have hden : ∀ x, x ≤ 1 → 0 < 1 - (1 - p) * x := fun x hx => by nlinarith
  have hfix : (p / (1 - (1 - p) * q)) ^ r = q := by
    have h := (isLeast_extinctionProb ν).1.2
    rwa [hφ q (by rw [abs_of_pos hq0]; exact hq1.le)] at h
  set ζ := p / (1 - (1 - p) * q) with hζdef
  have hζ0 : 0 < ζ := div_pos hp0 (hden q hq1.le)
  have hζ1 : ζ < 1 := by
    by_contra h
    have := one_le_pow₀ (n := r) (not_lt.1 h)
    rw [hfix] at this
    linarith
  have hzq : ζ * (1 - (1 - p) * ζ ^ r) = p := by
    rw [hfix]; exact div_mul_cancel₀ _ (hden q hq1.le).ne'
  -- the slope at `q`
  have hderiv : HasDerivAt (pgf id ν)
      (r * ζ ^ (r - 1) * (p * (1 - p) / (1 - (1 - p) * q) ^ 2)) q := by
    have hlin : HasDerivAt (fun x => 1 - (1 - p) * x) (-(1 - p)) q := by
      simpa using ((hasDerivAt_id q).const_mul (1 - p)).const_sub 1
    have hz : HasDerivAt (fun x => p / (1 - (1 - p) * x))
        (p * (1 - p) / (1 - (1 - p) * q) ^ 2) q := by
      have h := (hlin.inv (hden q hq1.le).ne').const_mul p
      convert h using 1
      · funext x
        rw [div_eq_mul_inv]
        rfl
      · rw [neg_neg, mul_div_assoc]
    have h := hz.pow r
    refine h.congr_of_eventuallyEq ?_
    have hnhds : Ioo (-1 : ℝ) 1 ∈ 𝓝 q := Ioo_mem_nhds (by linarith) hq1
    filter_upwards [hnhds] with x hx
    exact hφ x (abs_le.2 ⟨hx.1.le, hx.2.le⟩)
  have hγ : extinctionRate ν = r * ζ ^ (r - 1) * (p * (1 - p) / (1 - (1 - p) * q) ^ 2) :=
    hderiv.deriv
  have hdenq : 1 - (1 - p) * q = p / ζ := by
    rw [hζdef, div_div_cancel₀ hp0.ne']
  have hG : extinctionRate ν * p = r * (1 - p) * ζ * ζ ^ r := by
    have hpow : ζ ^ (r - 1) * ζ = ζ ^ r := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    have hp0' : p ≠ 0 := hp0.ne'
    have hζ0' : ζ ≠ 0 := hζ0.ne'
    rw [hγ, hdenq, ← hpow]
    field_simp
  refine ⟨⟨ζ, ⟨hζ0, hζ1⟩, hfix.symm, ?_⟩, fun x hx => ?_⟩
  · have h1 : 1 - ζ ^ (r + 1) ≠ 0 := by
      have := pow_lt_one₀ hζ0.le hζ1 (n := r + 1) (by omega)
      linarith
    rw [eq_div_iff h1]
    linear_combination (-1 : ℝ) * hzq
  -- the sign of `E(x)`
  have hx1 : x ≤ 1 := hx.2.trans hq1.le
  set s := p / (1 - (1 - p) * x) / ζ with hs
  have hs0 : 0 < s := div_pos (div_pos hp0 (hden x hx1)) hζ0
  have hz : s * ζ * (1 - (1 - p) * x) = p := by
    rw [hs, div_mul_cancel₀ _ hζ0.ne', div_mul_cancel₀ _ (hden x hx1).ne']
  have hkey := negBinomial_key (r := r) (by linarith) hζ0.ne' hζ1.ne hz hzq hG
  rw [hfix] at hkey
  have hφx : pgf id ν x = (s * ζ) ^ r := by
    rw [hφ x (abs_le.2 ⟨by linarith [hx.1], hx1⟩), hs, div_mul_cancel₀ _ hζ0.ne']
  have h1s : 0 < 1 - s * ζ := by
    have hxlt : x < 1 := lt_of_le_of_lt hx.2 hq1
    rw [hs, div_mul_cancel₀ _ hζ0.ne', sub_pos, div_lt_one (hden x hx1)]
    nlinarith [mul_lt_mul_of_pos_left hxlt (sub_pos.2 hp1)]
  have hE : ((s * ζ) ^ r - q) * ((1 - extinctionRate ν) * (1 - x) + extinctionRate ν * (1 - q)) -
      extinctionRate ν * (1 - q) * (x - q) =
      q * (1 - s * ζ) * ((s - 1) * chebyshevGap r s ζ) / s := by
    rw [eq_div_iff hs0.ne', mul_comm, hkey]
  rw [hφx, fracLinearMatch_le_iff hq0.le hq1 hγ0 hγ1 hx1,
    fracLinearMatch_eq_iff hq0.le hq1 hγ0 hγ1 hx1, hE]
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg hq0.le h1s.le)
    (chebyshevGap_nonneg r hs0 hζ0.le hζ1.le)) hs0.le, ?_⟩
  constructor
  · intro h
    by_contra hxq
    have hs1 : s ≠ 1 := by
      intro hs1
      apply hxq
      rw [hs1, one_mul] at hz
      have h1 : ζ * ((1 - p) * x) = ζ * ((1 - p) * q) := by
        rw [← hfix]; linear_combination hzq - hz
      exact mul_left_cancel₀ (by linarith : (1 - p) ≠ 0) (mul_left_cancel₀ hζ0.ne' h1)
    rw [div_eq_zero_iff, or_iff_left hs0.ne'] at h
    exact (mul_pos (mul_pos hq0 h1s) (chebyshevGap_pos hr hs0 hs1 hζ0.le hζ1)).ne' h
  · rintro rfl
    have hs1 : s = 1 := by
      rw [hs, ← hζdef, div_self hζ0.ne']
    rw [hs1]
    ring

/-- **Fractional-linear bounds for negative-binomial offspring** (Bürger 2026, Corollary 4.7).
For a natural number `r ≥ 2` and `μ > 1`, the probability `P⁽ⁿ⁾` of extinction by generation `n`
of the Galton–Watson process with offspring law `negBinomialMeasure r μ` satisfies the bounds of
`law_real_zero_mem_Icc_of_fracLinearMatch_le`. -/
theorem law_real_zero_mem_Icc_negBinomialMeasure {r : ℕ} (hr : 2 ≤ r) {μ : ℝ} (hμ : 1 < μ)
    (n : ℕ) :
    (law (negBinomialMeasure r μ) n).real {0} ∈ Icc (extinctionProb (negBinomialMeasure r μ) *
        (1 - extinctionRate (negBinomialMeasure r μ) ^ n) /
        (1 - extinctionRate (negBinomialMeasure r μ) ^ n *
          extinctionProb (negBinomialMeasure r μ)))
        (extinctionProb (negBinomialMeasure r μ)) ∧
      1 - (law (negBinomialMeasure r μ) n).real {0} ∈
        Icc (1 - extinctionProb (negBinomialMeasure r μ))
        ((1 - extinctionProb (negBinomialMeasure r μ)) /
          (1 - extinctionRate (negBinomialMeasure r μ) ^ n *
            (1 - (1 - extinctionProb (negBinomialMeasure r μ))))) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have : IsProbabilityMeasure (negBinomialMeasure r μ) :=
    isProbabilityMeasure_negBinomialMeasure hr0 (by linarith)
  have hq := extinctionProb_negBinomialMeasure_mem_Ioo (by omega : 1 ≤ r) hμ
  exact law_real_zero_mem_Icc_of_fracLinearMatch_le hq.1 hq.2 (fun x hx =>
    ((fracLinearMatch_le_pgf_negBinomialMeasure hr hμ).2 x hx).1) n

end NegativeBinomial

/-! ### At most three offspring -/

section AtMostThree

/-- The threshold `p₀⁽ʳ⁾ = 1/2 - (p₂ + p₃) / (8 p₃) · (p₂ + p₃ + √(8 p₃ + (p₂ + p₃)²))`
(Bürger 2026, eq. (4.37)), with Lean's division (`x / 0 = 0`); it is meant for `p₃ > 0`. -/
noncomputable def fracLinearThreshold (p₂ p₃ : ℝ) : ℝ :=
  1 / 2 - (p₂ + p₃) / (8 * p₃) * (p₂ + p₃ + Real.sqrt (8 * p₃ + (p₂ + p₃) ^ 2))

/-- The factorization of Bürger's eq. (C.4), with its denominator cleared: with
`p₀ = q (p₂ + p₃ + p₃ q)` (`q` a root of `p₃ x² + (p₂ + p₃) x = p₀`), `p₁ = 1 - p₀ - p₂ - p₃` and
`γ = p₁ + 2 p₂ q + 3 p₃ q²` (the slope at `q`), the quantity `E(x)` of the law on `{0, 1, 2, 3}`
with masses `p₀, p₁, p₂, p₃` satisfies `(p₂ + p₃ + 2 p₃ q) E(x) = (1 - γ) (1 - x) (q - x)² N(x)`,
where `N(x) = -p₃ + (p₂ + p₃ + 2 p₃ q) (p₂ + p₃ + p₃ q + p₃ x)`. -/
private lemma atMostThree_key {p₀ p₁ p₂ p₃ q γ : ℝ} (x : ℝ) (h0 : p₀ = q * (p₂ + p₃ + p₃ * q))
    (h1 : p₁ = 1 - p₀ - p₂ - p₃) (hγ : γ = p₁ + 2 * p₂ * q + 3 * p₃ * q ^ 2) :
    (p₂ + p₃ + 2 * p₃ * q) * ((p₀ + p₁ * x + p₂ * x ^ 2 + p₃ * x ^ 3 - q) *
        ((1 - γ) * (1 - x) + γ * (1 - q)) - γ * (1 - q) * (x - q)) =
      (1 - γ) * ((1 - x) * (q - x) ^ 2 *
        (-p₃ + (p₂ + p₃ + 2 * p₃ * q) * (p₂ + p₃ + p₃ * q + p₃ * x))) := by
  subst hγ h1 h0
  ring

/-- For `p₂ ≥ 0`, `p₃ > 0`, `q > 0` and `p₀ = q (p₂ + p₃ + p₃ q)`, `N(0) ≥ 0` iff `p₀⁽ʳ⁾ ≤ p₀`,
Bürger's explicit condition. -/
private lemma atMostThree_threshold {p₀ p₂ p₃ q : ℝ} (hp₂ : 0 ≤ p₂) (hp₃ : 0 < p₃)
    (hq : 0 < q) (h0 : p₀ = q * (p₂ + p₃ + p₃ * q)) :
    0 ≤ -p₃ + (p₂ + p₃ + 2 * p₃ * q) * (p₂ + p₃ + p₃ * q) ↔ fracLinearThreshold p₂ p₃ ≤ p₀ := by
  set s := p₂ + p₃ with hs
  have hs0 : 0 < s := by linarith
  set E := Real.sqrt (8 * p₃ + s ^ 2) with hE
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have hE2 : E ^ 2 = 8 * p₃ + s ^ 2 := Real.sq_sqrt (by positivity)
  have hEs : s ≤ E := by nlinarith
  set D := s + 2 * p₃ * q with hD
  have hD0 : 0 < D := by positivity
  set Dst := (E - s) / 2 with hDst
  have hDst0 : 0 ≤ Dst := by rw [hDst]; linarith
  have key1 : -p₃ + D * (s + p₃ * q) = (D - Dst) * (D + Dst + s) / 2 := by
    rw [hDst, hD]
    linear_combination (1 / 8 : ℝ) * hE2
  have key2 : 8 * p₃ * (p₀ - fracLinearThreshold p₂ p₃) = 2 * (D - Dst) * (D + Dst) := by
    rw [fracLinearThreshold, ← hs, ← hE, h0, hDst, hD]
    field_simp
    linear_combination hE2
  rw [key1, show fracLinearThreshold p₂ p₃ ≤ p₀ ↔ 0 ≤ 8 * p₃ * (p₀ - fracLinearThreshold p₂ p₃) by
    rw [mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg], key2]
  constructor
  · intro h
    have : 0 ≤ D - Dst := by
      by_contra hneg
      have : (D - Dst) * (D + Dst + s) / 2 < 0 := by
        have := mul_neg_of_neg_of_pos (not_le.1 hneg) (by linarith : 0 < D + Dst + s)
        linarith
      linarith
    exact mul_nonneg (by linarith) (by linarith)
  · intro h
    have : 0 ≤ D - Dst := by
      by_contra hneg
      have := mul_neg_of_neg_of_pos (not_le.1 hneg) (by linarith : 0 < D + Dst)
      linarith
    exact div_nonneg (mul_nonneg this (by linarith)) (by norm_num)

/-- **Fractional-linear bounds for at most three offspring** (Bürger 2026, Theorem 4.11 and
Corollary 4.12(1)). Let `ν` be an offspring law on `{0, 1, 2, 3}` (`ν {k} = 0` for `k ≥ 4`) with
masses `pₖ = ν {k}`, `p₀ > 0`, `p₃ > 0` and mean `> 1`, that is `p₀ < p₂ + 2 p₃`; let `q` be its
extinction probability, `γ = extinctionRate ν` the slope of its generating function `φ` at `q`,
`φ_FL = fracLinearMatch q γ`, and `P⁽ⁿ⁾ = P(Z_n = 0)`. Then each of the following holds iff
`p₀⁽ʳ⁾ ≤ p₀`, where `p₀⁽ʳ⁾ = fracLinearThreshold p₂ p₃` depends on `p₂` and `p₃` only:
`q (1 - γ ^ n) / (1 - γ ^ n q) ≤ P⁽ⁿ⁾` for every `n`; `φ_FL ≤ φ` on `[0, q]`; and `φ_FL ≤ φ` on
`[0, 1]`. Unlike Bürger's region (4.53), the characterization does not ask for `p₁ > 0`. -/
theorem fracLinearMatch_le_iff_of_support_subset {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h4 : ∀ k, 4 ≤ k → ν {k} = 0) (hp₀ : 0 < ν.real {0}) (hp₃ : 0 < ν.real {3})
    (hm : ν.real {0} < ν.real {2} + 2 * ν.real {3}) :
    ((∀ n : ℕ, extinctionProb ν * (1 - extinctionRate ν ^ n) /
        (1 - extinctionRate ν ^ n * extinctionProb ν) ≤ (law ν n).real {0}) ↔
        fracLinearThreshold (ν.real {2}) (ν.real {3}) ≤ ν.real {0}) ∧
      ((∀ x ∈ Icc 0 (extinctionProb ν),
        fracLinearMatch (extinctionProb ν) (extinctionRate ν) x ≤ pgf id ν x) ↔
        fracLinearThreshold (ν.real {2}) (ν.real {3}) ≤ ν.real {0}) ∧
      ((∀ x ∈ Icc (0 : ℝ) 1,
        fracLinearMatch (extinctionProb ν) (extinctionRate ν) x ≤ pgf id ν x) ↔
        fracLinearThreshold (ν.real {2}) (ν.real {3}) ≤ ν.real {0}) := by
  set p₀ := ν.real {0}
  set p₁ := ν.real {1}
  set p₂ := ν.real {2}
  set p₃ := ν.real {3}
  have hp₂ : 0 ≤ p₂ := measureReal_nonneg
  have hφ : ∀ x, |x| ≤ 1 → pgf id ν x = p₀ + p₁ * x + p₂ * x ^ 2 + p₃ * x ^ 3 := by
    intro x hx
    rw [pgf_eq_tsum id ν measurable_id hx, tsum_eq_sum (s := Finset.range 4)]
    · simp only [id_eq, Set.ofPred_eq_eq_singleton, Finset.sum_range_succ, Finset.sum_range_zero]
      ring
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      simp [measureReal_def, h4 k hk]
  have hsum : p₀ + p₁ + p₂ + p₃ = 1 := by
    have := hφ 1 (by norm_num)
    rw [pgf_one] at this
    linarith
  -- the extinction probability
  have hfix0 : ∀ x, |x| ≤ 1 → pgf id ν x - x = (1 - x) * (p₀ - (p₂ + p₃) * x - p₃ * x ^ 2) := by
    intro x hx
    rw [hφ x hx]
    linear_combination x * hsum
  have hq1 : extinctionProb ν < 1 := by
    have hcont : ContinuousOn (fun x : ℝ => p₀ - (p₂ + p₃) * x - p₃ * x ^ 2) (Icc 0 1) := by
      fun_prop
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' (zero_le_one) hcont
      (⟨by norm_num; linarith, by norm_num; exact hp₀⟩ :
        (0 : ℝ) ∈ Ioo (p₀ - (p₂ + p₃) * 1 - p₃ * 1 ^ 2) (p₀ - (p₂ + p₃) * 0 - p₃ * 0 ^ 2))
    have hcfix : pgf id ν c = c := by
      have := hfix0 c (abs_le.2 ⟨by linarith [hc.1], hc.2.le⟩)
      simp only at hc0
      rw [hc0, mul_zero, sub_eq_zero] at this
      exact this
    exact lt_of_le_of_lt ((isLeast_extinctionProb ν).2 ⟨⟨hc.1.le, hc.2.le⟩, hcfix⟩) hc.2
  have hq0 : 0 < extinctionProb ν := by
    have h1 : (law ν 1).real {0} ≤ extinctionProb ν :=
      le_ciSup (f := fun n => (law ν n).real {0})
        ⟨1, by rintro _ ⟨j, rfl⟩; exact measureReal_le_one⟩ 1
    rw [law_real_zero, Function.iterate_one, hφ 0 (by norm_num)] at h1
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1
    linarith
  set q := extinctionProb ν with hq
  have habs : |q| ≤ 1 := by rw [abs_of_pos hq0]; exact hq1.le
  have hroot : p₀ = q * (p₂ + p₃ + p₃ * q) := by
    have h := hfix0 q habs
    rw [(isLeast_extinctionProb ν).1.2, sub_self] at h
    rcases mul_eq_zero.1 h.symm with h | h
    · exact absurd h (by linarith)
    · linarith
  -- the slope at `q`
  have hderiv : HasDerivAt (pgf id ν) (p₁ + 2 * p₂ * q + 3 * p₃ * q ^ 2) q := by
    have h : HasDerivAt (fun x : ℝ => p₀ + p₁ * x + p₂ * x ^ 2 + p₃ * x ^ 3)
        (p₁ + 2 * p₂ * q + 3 * p₃ * q ^ 2) q := by
      have := ((((hasDerivAt_id q).const_mul p₁).const_add p₀).add
        (((hasDerivAt_id q).pow 2).const_mul p₂)).add (((hasDerivAt_id q).pow 3).const_mul p₃)
      convert this using 1
      · funext x
        simp only [Pi.add_apply, id_eq, Pi.pow_apply]
      · simp only [id_eq]
        push_cast
        ring
    refine h.congr_of_eventuallyEq ?_
    have hnhds : Ioo (-1 : ℝ) 1 ∈ 𝓝 q := Ioo_mem_nhds (by linarith) hq1
    filter_upwards [hnhds] with x hx
    exact hφ x (abs_le.2 ⟨hx.1.le, hx.2.le⟩)
  have hγ : extinctionRate ν = p₁ + 2 * p₂ * q + 3 * p₃ * q ^ 2 := hderiv.deriv
  obtain ⟨hγ0, hγ1⟩ := extinctionRate_mem_Ioo hq0 hq1
  set γ := extinctionRate ν with hγdef
  have hD0 : 0 < p₂ + p₃ + 2 * p₃ * q := by positivity
  set N0 := -p₃ + (p₂ + p₃ + 2 * p₃ * q) * (p₂ + p₃ + p₃ * q) with hN0
  -- `φ_FL ≤ φ` at `x` iff `(1 - x) (q - x)² N(x) ≥ 0`
  have hsign : ∀ x ∈ Icc (0 : ℝ) 1, (fracLinearMatch q γ x ≤ pgf id ν x ↔
      0 ≤ (1 - x) * (q - x) ^ 2 *
        (-p₃ + (p₂ + p₃ + 2 * p₃ * q) * (p₂ + p₃ + p₃ * q + p₃ * x))) := by
    intro x hx
    rw [fracLinearMatch_le_iff hq0.le hq1 hγ0 hγ1 hx.2,
      hφ x (abs_le.2 ⟨by linarith [hx.1], hx.2⟩),
      ← mul_nonneg_iff_of_pos_left hD0, atMostThree_key x hroot (by linarith) hγ,
      mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 1 - γ)]
  -- `N(0) ≥ 0` gives the comparison on `[0, 1]`
  have hall : 0 ≤ N0 → ∀ x ∈ Icc (0 : ℝ) 1, fracLinearMatch q γ x ≤ pgf id ν x := by
    intro hN x hx
    rw [hsign x hx]
    refine mul_nonneg (mul_nonneg (by linarith [hx.2]) (sq_nonneg _)) ?_
    have : 0 ≤ (p₂ + p₃ + 2 * p₃ * q) * (p₃ * x) := mul_nonneg hD0.le (mul_nonneg hp₃.le hx.1)
    linarith
  -- the comparison at `0` gives `N(0) ≥ 0`
  have hzero : fracLinearMatch q γ 0 ≤ pgf id ν 0 → 0 ≤ N0 := by
    intro h
    rw [hsign 0 ⟨le_rfl, zero_le_one⟩] at h
    simp only [sub_zero, one_mul, mul_zero, add_zero] at h
    exact nonneg_of_mul_nonneg_right (by linarith) (pow_pos hq0 2)
  have hthr := atMostThree_threshold hp₂ hp₃ hq0 hroot
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => hthr.1 (hzero (h 0 ⟨le_rfl, hq0.le⟩)),
    fun h x hx => hall (hthr.2 h) x ⟨hx.1, hx.2.trans hq1.le⟩⟩,
    ⟨fun h => hthr.1 (hzero (h 0 ⟨le_rfl, zero_le_one⟩)), fun h => hall (hthr.2 h)⟩⟩
  · -- the bound at `n = 1` is the comparison at `0`
    have h1 := h 1
    have hFL0 : fracLinearMatch q γ 0 = q * (1 - γ ^ 1) / (1 - γ ^ 1 * q) := by
      simpa using iterate_fracLinearMatch_zero hq0 hq1 hγ0.le hγ1 1
    rw [← hFL0, law_real_zero, Function.iterate_one] at h1
    exact hthr.1 (hzero h1)
  · intro n
    exact (law_real_zero_mem_Icc_of_fracLinearMatch_le hq0 hq1
      (fun x hx => hall (hthr.2 h) x ⟨hx.1, hx.2.trans hq1.le⟩) n).1.1

end AtMostThree

/-! ### Poisson offspring -/

section Poisson

open Real

/-- The analytic core of Bürger's Theorem 4.1: for `m > 1` and a root `q ∈ (0, 1)` of
`exp (m (q - 1)) = q`, the fractional-linear function with value `q` and slope `m q` at `q` lies
below `x ↦ exp (m (x - 1))` on `[0, 1]`, with equality only at `q` and `1`. With
`w = (1 - m q) / (1 - m q²)`, `ρ = q w` and `a = 1 - w - ρ > 0`, the function
`h x = m (x - 1) - log (ρ + a x) + log (1 - w x)` vanishes at `q` and `1`, and `h' q = 0`; the sign
of `h'` is that of the concave quadratic `m (ρ + a x) (1 - w x) - (1 - w) (1 - ρ)`, whose second
root lies in `(q, 1)` by Rolle's theorem. So `h` decreases, increases and decreases again, and
`h > 0` off `{q, 1}`. -/
private lemma poisson_key {m q : ℝ} (hm : 1 < m) (hq0 : 0 < q) (hq1 : q < 1)
    (hfix : exp (m * (q - 1)) = q) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    fracLinearMatch q (m * q) x ≤ exp (m * (x - 1)) ∧
      (fracLinearMatch q (m * q) x = exp (m * (x - 1)) ↔ x = q ∨ x = 1) := by
  set γ := m * q with hγdef
  -- `q < γ < 1`
  have hqγ : q < γ := by rw [hγdef]; nlinarith
  have hγ1 : γ < 1 := by
    set t := m * (1 - q) with ht
    have ht0 : 0 < t := by rw [ht]; nlinarith
    have hexp : q * exp t = 1 := by
      rw [← hfix, ← exp_add, ht]
      ring_nf
      exact exp_zero
    have h1 := add_one_lt_exp ht0.ne'
    have h2 : q * (t + 1) < 1 := by nlinarith
    have h3 : γ * (1 - q) < 1 - q := by rw [hγdef, ht] at *; nlinarith
    nlinarith
  have hγ0 : 0 < γ := by linarith
  have hc : 0 < 1 - q * γ := by nlinarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (1 - γ) / (1 - q * γ) := ⟨_, rfl⟩
  have hwc : w * (1 - q * γ) = 1 - γ := by rw [hw]; exact div_mul_cancel₀ _ hc.ne'
  have hw0 : 0 < w := by rw [hw]; exact div_pos (by linarith) hc
  have hw1 : w < 1 := by
    rw [hw, div_lt_one hc]; nlinarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = q * w := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact mul_pos hq0 hw0
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 - w - ρ := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    -- `a (1 - q γ) = (1 - q γ) - (1 - γ) (1 + q) = γ - q`
    have : a * (1 - q * γ) = γ - q := by rw [ha, hρ]; linear_combination (-(1 + q)) * hwc
    by_contra h
    nlinarith
  have hFL : ∀ y, fracLinearMatch q γ y = (ρ + a * y) / (1 - w * y) := by
    intro y
    rw [fracLinearMatch, fracLinear, ← hw, ← hρ, ← ha, mul_comm y, mul_comm y]
  have hnum : ∀ y ∈ Icc (0 : ℝ) 1, 0 < ρ + a * y := fun y hy => by
    have := mul_nonneg ha0.le hy.1; linarith
  have hden : ∀ y ∈ Icc (0 : ℝ) 1, 0 < 1 - w * y := fun y hy => by
    have := mul_le_of_le_one_right hw0.le hy.2; linarith
  -- the function `h` and its derivative
  set h : ℝ → ℝ := fun y => m * (y - 1) - log (ρ + a * y) + log (1 - w * y) with hh
  set h' : ℝ → ℝ := fun y => m - a / (ρ + a * y) - w / (1 - w * y) with hh'
  have hderiv : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt h (h' y) y := by
    intro y hy
    have h1 : HasDerivAt (fun y => m * (y - 1)) m y := by
      simpa using ((hasDerivAt_id y).sub_const 1).const_mul m
    have h2 : HasDerivAt (fun y => log (ρ + a * y)) (a / (ρ + a * y)) y := by
      have := (((hasDerivAt_id y).const_mul a).const_add ρ).log (hnum y hy).ne'
      simpa using this
    have h3 : HasDerivAt (fun y => log (1 - w * y)) (-w / (1 - w * y)) y := by
      have := (((hasDerivAt_id y).const_mul w).const_sub 1).log (hden y hy).ne'
      simpa using this
    have := (h1.sub h2).add h3
    convert this using 1
    rw [hh']
    ring
  have hcont : ContinuousOn h (Icc 0 1) := fun y hy =>
    (hderiv y hy).continuousAt.continuousWithinAt
  -- the values at `q` and `1`
  have hFLq : ρ + a * q = q * (1 - w * q) := by rw [ha, hρ]; ring
  have hlogq : log q = m * (q - 1) := by rw [← log_exp (m * (q - 1)), hfix]
  have hq_mem : q ∈ Icc (0 : ℝ) 1 := ⟨hq0.le, hq1.le⟩
  have hhq : h q = 0 := by
    simp only [hh]
    rw [hFLq, log_mul hq0.ne' (hden q hq_mem).ne', hlogq]
    ring
  have hh1 : h 1 = 0 := by
    simp only [hh]
    rw [show ρ + a * 1 = 1 - w * 1 by rw [ha]; ring]
    ring
  -- the sign of `h'` is that of `Q y = m (ρ + a y) (1 - w y) - (1 - w) (1 - ρ)`
  set Q : ℝ → ℝ := fun y => m * (ρ + a * y) * (1 - w * y) - (1 - w) * (1 - ρ) with hQ
  have hh'Q : ∀ y ∈ Icc (0 : ℝ) 1, h' y = Q y / ((ρ + a * y) * (1 - w * y)) := by
    intro y hy
    have h1 := (hnum y hy).ne'
    have h2 := (hden y hy).ne'
    have h1' : ρ + y * a ≠ 0 := by rwa [mul_comm]
    have h2' : 1 - y * w ≠ 0 := by rwa [mul_comm]
    rw [eq_div_iff (mul_ne_zero h1 h2)]
    simp only [hh', hQ]
    field_simp
    rw [ha]
    ring
  have hsignQ : ∀ y ∈ Icc (0 : ℝ) 1, (0 < h' y ↔ 0 < Q y) ∧ (h' y < 0 ↔ Q y < 0) := by
    intro y hy
    have hpos := mul_pos (hnum y hy) (hden y hy)
    rw [hh'Q y hy]
    exact ⟨by rw [lt_div_iff₀ hpos, zero_mul], by rw [div_lt_iff₀ hpos, zero_mul]⟩
  have hQq : Q q = 0 := by
    simp only [hQ]
    rw [hFLq, hρ]
    linear_combination (1 - w * q) * hwc
  -- Rolle: a second root of `Q` in `(q, 1)`
  obtain ⟨c, hc_mem, hc0⟩ := exists_hasDerivAt_eq_zero hq1
    (hcont.mono (Icc_subset_Icc hq0.le le_rfl)) (hhq.trans hh1.symm)
    fun y hy => hderiv y ⟨hq0.le.trans hy.1.le, hy.2.le⟩
  have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨hq0.le.trans hc_mem.1.le, hc_mem.2.le⟩
  have hQc : Q c = 0 := by
    have := hh'Q c hc01
    rw [hc0, eq_comm, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (mul_pos (hnum c hc01) (hden c hc01)).ne'
  -- `Q y = A (y - q) (y - c)` with `A = - m w a < 0`
  have hQfac : ∀ y, Q y = -(m * w * a) * (y - q) * (y - c) := by
    intro y
    have hqc : q - c ≠ 0 := sub_ne_zero.2 hc_mem.1.ne
    simp only [hQ] at hQq hQc ⊢
    have hB : m * (a - ρ * w) = -(-(m * w * a)) * (q + c) := by
      have : (q - c) * (m * (a - ρ * w) + (-(m * w * a)) * (q + c)) = 0 := by
        linear_combination hQq - hQc
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hqc
      · linarith
    linear_combination hQq + (y - q) * hB
  have hA : 0 < m * w * a := mul_pos (mul_pos (by linarith) hw0) ha0
  -- monotonicity of `h` on the three pieces
  have hderiv_eq : ∀ y ∈ Ioo (0 : ℝ) 1, deriv h y = h' y := fun y hy =>
    (hderiv y ⟨hy.1.le, hy.2.le⟩).deriv
  have hanti1 : StrictAntiOn h (Icc 0 q) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 q) (hcont.mono (Icc_subset_Icc le_rfl hq1.le))
      fun y hy => ?_
    rw [interior_Icc] at hy
    rw [hderiv_eq y ⟨hy.1, hy.2.trans hq1⟩]
    refine ((hsignQ y ⟨hy.1.le, (hy.2.trans hq1).le⟩).2).2 ?_
    rw [hQfac y]
    have : 0 < (y - q) * (y - c) := mul_pos_of_neg_of_neg (by linarith [hy.2])
      (by linarith [hy.2, hc_mem.1])
    nlinarith
  have hmono : StrictMonoOn h (Icc q c) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc q c)
      (hcont.mono (Icc_subset_Icc hq0.le hc_mem.2.le)) fun y hy => ?_
    rw [interior_Icc] at hy
    have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨hq0.trans hy.1, hy.2.trans hc_mem.2⟩
    rw [hderiv_eq y hy01]
    refine ((hsignQ y ⟨hy01.1.le, hy01.2.le⟩).1).2 ?_
    rw [hQfac y]
    have : (y - q) * (y - c) < 0 := mul_neg_of_pos_of_neg (by linarith [hy.1])
      (by linarith [hy.2])
    nlinarith
  have hanti2 : StrictAntiOn h (Icc c 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc c 1)
      (hcont.mono (Icc_subset_Icc hc01.1 le_rfl)) fun y hy => ?_
    rw [interior_Icc] at hy
    have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨hc01.1.trans_lt hy.1, hy.2⟩
    rw [hderiv_eq y hy01]
    refine ((hsignQ y ⟨hy01.1.le, hy01.2.le⟩).2).2 ?_
    rw [hQfac y]
    have : 0 < (y - q) * (y - c) := mul_pos (by linarith [hy.1, hc_mem.1]) (by linarith [hy.1])
    nlinarith
  -- `h ≥ 0` on `[0, 1]`, and `h = 0` only at `q` and `1`
  have hpos : ∀ y ∈ Icc (0 : ℝ) 1, y ≠ q → y ≠ 1 → 0 < h y := by
    intro y hy hyq hy1
    rcases lt_or_gt_of_ne hyq with hlt | hgt
    · rw [← hhq]; exact hanti1 ⟨hy.1, hlt.le⟩ ⟨hq0.le, le_rfl⟩ hlt
    · rcases le_or_gt y c with hyc | hyc
      · rw [← hhq]; exact hmono ⟨le_rfl, hc_mem.1.le⟩ ⟨hgt.le, hyc⟩ hgt
      · rw [← hh1]
        exact hanti2 ⟨hyc.le, hy.2⟩ ⟨hc_mem.2.le, le_rfl⟩ (lt_of_le_of_ne hy.2 hy1)
  have hnonneg : 0 ≤ h x := by
    by_cases hxq : x = q
    · rw [hxq, hhq]
    by_cases hx1 : x = 1
    · rw [hx1, hh1]
    exact (hpos x hx hxq hx1).le
  -- back to the generating functions
  have hFLx : fracLinearMatch q γ x = exp (m * (x - 1)) * exp (-h x) := by
    rw [hFL, ← exp_add]
    simp only [hh]
    rw [show m * (x - 1) + -(m * (x - 1) - log (ρ + a * x) + log (1 - w * x)) =
      log (ρ + a * x) - log (1 - w * x) by ring, exp_sub, exp_log (hnum x hx),
      exp_log (hden x hx)]
  rw [hFLx]
  refine ⟨mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.2 (by linarith)), ?_⟩
  constructor
  · intro heq
    by_contra hne
    push Not at hne
    have := hpos x hx hne.1 hne.2
    have h1 : exp (-h x) < 1 := exp_lt_one_iff.2 (by linarith)
    have : exp (m * (x - 1)) * exp (-h x) < exp (m * (x - 1)) :=
      mul_lt_of_lt_one_right (exp_pos _) h1
    linarith
  · rintro (rfl | rfl)
    · rw [hhq, neg_zero, exp_zero, mul_one]
    · rw [hh1, neg_zero, exp_zero, mul_one]

-- The computation of `MathlibExt.Biology.PopulationGenetics.Haldane.pgf_poissonMeasure`, which
-- lives in `Domains` and so cannot be imported here.
private lemma pgf_poissonMeasure' (r : NNReal) (x : ℝ) :
    pgf id (poissonMeasure r) x = exp (r * (x - 1)) := by
  have hint : Integrable (fun n : ℕ => x ^ n) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    convert (Real.summable_pow_div_factorial ((r : ℝ) * |x|)).mul_left (exp (-r)) using 1
    ext n
    simp only [Real.norm_eq_abs, abs_pow, mul_pow]
    ring
  simp only [pgf, id_eq]
  rw [integral_poissonMeasure' hint]
  calc
    ∑' n, (exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial) • x ^ n =
        exp (-r) * ∑' n, ((r : ℝ) * x) ^ n / n.factorial := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      simp only [smul_eq_mul, mul_pow]
      ring
    _ = exp (-r) * exp ((r : ℝ) * x) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * x)).tsum_eq, ← Real.exp_eq_exp_ℝ]
    _ = exp (r * (x - 1)) := by
      rw [← exp_add]
      congr 1
      ring

/-- For `m > 1` the extinction probability `q` of the Poisson(`m`) process lies in `(0, 1)` and
solves `exp (m (q - 1)) = q`. -/
private lemma extinctionProb_poissonMeasure {m : NNReal} (hm : 1 < m) :
    extinctionProb (poissonMeasure m) ∈ Ioo 0 1 ∧
      exp (m * (extinctionProb (poissonMeasure m) - 1)) = extinctionProb (poissonMeasure m) := by
  set ν := poissonMeasure m
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hfix : exp (m * (extinctionProb ν - 1)) = extinctionProb ν := by
    have := (isLeast_extinctionProb ν).1.2
    rwa [pgf_poissonMeasure'] at this
  refine ⟨⟨?_, ?_⟩, hfix⟩
  · rw [← hfix]; exact exp_pos _
  · -- a fixed point below `1`, by the intermediate value theorem
    set u : ℝ := (m - 1) / 2 with hu
    have hu0 : 0 < u := by rw [hu]; linarith
    set x₀ : ℝ := 1 - u / m with hx₀
    have hm0 : (0 : ℝ) < m := by linarith
    have hx₀0 : 0 ≤ x₀ := by
      rw [hx₀, sub_nonneg, div_le_one hm0, hu]; linarith
    have hx₀1 : x₀ < 1 := by rw [hx₀]; have := div_pos hu0 hm0; linarith
    set g : ℝ → ℝ := fun x => exp (m * (x - 1)) - x with hg
    have hcont : ContinuousOn g (Icc 0 x₀) := by rw [hg]; fun_prop
    have hg0 : 0 < g 0 := by simp only [hg]; linarith [exp_pos (m * (0 - 1))]
    have hgx₀ : g x₀ < 0 := by
      simp only [hg]
      have he : m * (x₀ - 1) = -u := by rw [hx₀]; field_simp; ring
      rw [he]
      have h1 : 1 + u ≤ exp u := by linarith [add_one_le_exp u]
      have h2 : exp (-u) * exp u = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      -- `exp (-u) ≤ 1 / (1 + u) < 1 - u / m`
      have h3 : exp (-u) * (1 + u) ≤ exp (-u) * exp u :=
        mul_le_mul_of_nonneg_left h1 (exp_pos _).le
      rw [h2] at h3
      have h4 : (1 - u / m) * (1 + u) > 1 := by
        have : (1 - u / m) * (1 + u) - 1 = u * (m - 1 - u) / m := by field_simp; ring
        have h5 : 0 < u * (m - 1 - u) / m := div_pos (mul_pos hu0 (by rw [hu]; linarith)) hm0
        linarith
      nlinarith [exp_pos (-u)]
    obtain ⟨c, hc, hgc⟩ := intermediate_value_Ioo' hx₀0 hcont ⟨hgx₀, hg0⟩
    have hcfix : pgf id ν c = c := by
      rw [pgf_poissonMeasure']
      simp only [hg] at hgc
      linarith
    exact lt_of_le_of_lt ((isLeast_extinctionProb ν).2 ⟨⟨hc.1.le, (hc.2.trans hx₀1).le⟩, hcfix⟩)
      (hc.2.trans hx₀1)

/-- If the extinction probability `q` of the Poisson(`m`) process solves `exp (m (q - 1)) = q`,
the slope of its generating function at `q` is `m q`. -/
private lemma extinctionRate_poissonMeasure {m : NNReal}
    (h : exp (m * (extinctionProb (poissonMeasure m) - 1)) = extinctionProb (poissonMeasure m)) :
    extinctionRate (poissonMeasure m) = m * extinctionProb (poissonMeasure m) := by
  have hpgf : pgf id (poissonMeasure m) = fun x => exp (m * (x - 1)) :=
    funext (pgf_poissonMeasure' m)
  have hd := (((hasDerivAt_id (extinctionProb (poissonMeasure m))).sub_const 1).const_mul
    (m : ℝ)).exp
  simp only [id_eq, mul_one] at hd
  rw [extinctionRate, hpgf, hd.deriv, h, mul_comm]

/-- **Fractional-linear comparison for Poisson offspring** (Bürger 2026, Theorem 4.1). Let
`m > 1` and let `q` be the extinction probability of the Galton–Watson process with Poisson
offspring law of mean `m` (Mathlib's `poissonMeasure m`, whose mean is `m` by
`MathlibExt.Biology.PopulationGenetics.Haldane.mean_poissonMeasure`), whose generating function is
`φ x = exp (m (x - 1))` (`pgf_poissonMeasure'`). Then the fractional-linear function
`φ_FL = fracLinearMatch q γ` with value `q` and slope `γ = extinctionRate (poissonMeasure m)` at `q`
satisfies `φ_FL x ≤ φ x` for every `x ∈ [0, 1]`, with equality only at `x = q` and `x = 1`. -/
theorem fracLinearMatch_le_pgf_poissonMeasure {m : NNReal} (hm : 1 < m) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    fracLinearMatch (extinctionProb (poissonMeasure m)) (extinctionRate (poissonMeasure m)) x ≤
        pgf id (poissonMeasure m) x ∧
      (fracLinearMatch (extinctionProb (poissonMeasure m)) (extinctionRate (poissonMeasure m)) x =
        pgf id (poissonMeasure m) x ↔ x = extinctionProb (poissonMeasure m) ∨ x = 1) := by
  obtain ⟨⟨hq0, hq1⟩, hfix⟩ := extinctionProb_poissonMeasure hm
  have hγ : extinctionRate (poissonMeasure m) = m * extinctionProb (poissonMeasure m) :=
    extinctionRate_poissonMeasure hfix
  rw [hγ, pgf_poissonMeasure']
  exact poisson_key (by exact_mod_cast hm) hq0 hq1 hfix hx

/-- **Fractional-linear bounds for Poisson offspring** (Bürger 2026, Corollary 4.2). For `m > 1`,
the probability `P⁽ⁿ⁾` of extinction by generation `n` of the Galton–Watson process with Poisson
offspring law of mean `m` satisfies the bounds of `law_real_zero_mem_Icc_of_fracLinearMatch_le`,
with `q = extinctionProb (poissonMeasure m)` and `γ = extinctionRate (poissonMeasure m)`:
`q (1 - γ ^ n) / (1 - γ ^ n q) ≤ P⁽ⁿ⁾ ≤ q`, and equivalently
`S ≤ 1 - P⁽ⁿ⁾ ≤ S / (1 - γ ^ n (1 - S))` with `S = 1 - q`, for every `n`. -/
theorem law_real_zero_mem_Icc_poissonMeasure {m : NNReal} (hm : 1 < m) (n : ℕ) :
    (law (poissonMeasure m) n).real {0} ∈ Icc (extinctionProb (poissonMeasure m) *
        (1 - extinctionRate (poissonMeasure m) ^ n) /
        (1 - extinctionRate (poissonMeasure m) ^ n * extinctionProb (poissonMeasure m)))
        (extinctionProb (poissonMeasure m)) ∧
      1 - (law (poissonMeasure m) n).real {0} ∈ Icc (1 - extinctionProb (poissonMeasure m))
        ((1 - extinctionProb (poissonMeasure m)) /
          (1 - extinctionRate (poissonMeasure m) ^ n *
            (1 - (1 - extinctionProb (poissonMeasure m))))) :=
  have hq := (extinctionProb_poissonMeasure hm).1
  law_real_zero_mem_Icc_of_fracLinearMatch_le hq.1 hq.2 (fun _ hx =>
    (fracLinearMatch_le_pgf_poissonMeasure hm ⟨hx.1, hx.2.trans hq.2.le⟩).1) n

end Poisson

end MathlibExt.Probability.GaltonWatson
