/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeDensityHurwitzNormValuationsIn

/-!
# Density of Hurwitz quaternions with norm in Rankin's greedy set

A positive integer lies in Rankin's greedy set when every exponent in its prime factorization
has only zeros and ones in base three. The density of Hurwitz quaternions with norms in this set
is an Euler product over the odd primes with a separate factor at two.

## References

* [M. Asada et al., *Avoiding 3-Term Geometric Progressions in Hurwitz Quaternions*
  (§3, Theorem 7)][asada2024hurwitz].
-/

namespace MetaMathlibExt

open Finset Filter

set_option quotPrecheck false in
/-- The Hurwitz order: quaternions with all coordinates in `ℤ` or all in `ℤ + 1/2`. -/
local notation "𝐇" => Set.ofPred fun q : Quaternion ℚ =>
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)
set_option quotPrecheck false in
/-- `S(N)`: nonzero Hurwitz quaternions of norm at most `N`. -/
local notation "𝐒" N:max => Set.ofPred fun q : Quaternion ℚ =>
  q ∈ 𝐇 ∧ q ≠ 0 ∧ Quaternion.normSq q ≤ ((N : ℕ) : ℚ)
set_option quotPrecheck false in
/-- `S(G)`: Hurwitz quaternions whose norm lies in `G ⊆ ℕ`. -/
local notation "𝐒ᴳ" G:max => Set.ofPred fun q : Quaternion ℚ =>
  q ∈ 𝐇 ∧ ∃ n ∈ G, Quaternion.normSq q = ((n : ℕ) : ℚ)
set_option quotPrecheck false in
/-- The density ratio `|A ∩ S(N)| / |S(N)|`. -/
local notation "ρ" A:max N:max =>
  ((Set.ncard (A ∩ 𝐒 N) : ℝ) / (Set.ncard (𝐒 N) : ℝ))
set_option quotPrecheck false in
/-- Rankin's greedy set `G₃*(ℕ₊)`: positive integers whose prime valuations have no
ternary digit `2`. -/
local notation "𝐆ʳ" => Set.ofPred fun n : ℕ =>
  0 < n ∧ ∀ p : ℕ, p.Prime → 2 ∉ Nat.digits 3 (n.factorization p)

private abbrev exponents : Set ℕ := {k | 2 ∉ Nat.digits 3 k}

-- Appending a low ternary digit preserves admission precisely when that digit is not two.
private theorem mem_exponents_add (n r : ℕ) (hr : r < 3) :
    3 * n + r ∈ exponents ↔ r ≠ 2 ∧ n ∈ exponents := by
  by_cases h : r = 0 ∧ n = 0
  · simp [h.1, h.2, exponents]
  · have hn : r ≠ 0 ∨ n ≠ 0 := by omega
    simp [exponents, Nat.add_comm (3 * n) r, Nat.digits_add 3 (by decide) r n hr hn, eq_comm]

-- Group three successive terms by their common higher digits.
private theorem sum_triplets (x : ℝ) (m : ℕ) :
    (∑ k ∈ range (3 * m), exponents.indicator (x ^ ·) k) =
      (1 + x) * ∑ k ∈ range m, exponents.indicator ((x ^ 3) ^ ·) k := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ ((exponents.indicator _) : ℕ → ℝ),
      mul_add]
    congr 1
    have h₀ : 3 * m ∈ exponents ↔ m ∈ exponents := by
      simpa using mem_exponents_add m 0 (by decide)
    have h₁ : 3 * m + 1 ∈ exponents ↔ m ∈ exponents := by
      simpa using mem_exponents_add m 1 (by decide)
    have h₂ : 3 * m + 2 ∉ exponents := by simp [mem_exponents_add m 2 (by decide)]
    simp only [sum_range_succ, sum_range_zero, zero_add, Set.indicator_apply,
      h₀, h₁, ite_eq_right h₂, add_zero, pow_succ x (3 * m), pow_mul]
    split_ifs <;> ring

-- The cutoff at 3^m allows one independent choice for each of the first m digits.
private theorem sum_digits_pow (m : ℕ) (x : ℝ) :
    (∑ k ∈ range (3 ^ m), exponents.indicator (x ^ ·) k) =
      ∏ i ∈ range m, (1 + x ^ (3 ^ i)) := by
  induction m generalizing x with
  | zero => simp [exponents]
  | succ m ih =>
    rw [pow_succ' 3 m, sum_triplets, ih, prod_range_succ']
    simp only [pow_succ' 3, pow_mul, pow_zero, pow_one, mul_comm]

private theorem exponent_series {x : ℝ} (hx : 1 < x) :
    (∑' k : exponents, 1 / x ^ (k : ℕ)) = ∏' i : ℕ, (1 + 1 / x ^ (3 ^ i)) := by
  simp only [one_div, ← inv_pow]
  rw [_root_.tsum_subtype exponents (x⁻¹ ^ ·)]
  have hs := summable_geometric_of_lt_one (inv_nonneg.mpr (by positivity : 0 ≤ x))
    (inv_lt_one_of_one_lt₀ hx)
  have hm := pow_right_strictMono₀ (by decide : 1 < (3 : ℕ))
  have ht := (hs.indicator exponents).hasSum.tendsto_sum_nat.comp hm.tendsto_atTop
  have hp := Real.multipliable_one_add_of_summable (hs.comp_injective hm.injective)
  exact tendsto_nhds_unique (ht.congr (fun m => sum_digits_pow m x⁻¹)) hp.hasProd.tendsto_prod_nat

/-- **Density of Hurwitz quaternions with norm in Rankin's greedy set.** A Hurwitz quaternion is a
quaternion whose four rational coordinates are either all integers or all halves of odd integers;
its norm is the sum of the squares of its coordinates. For a natural number $N$ let $S(N)$ be the
set of nonzero Hurwitz quaternions of norm at most $N$. Let $G$ be the set of positive integers
$n$ such that, for every prime $p$, the base-$3$ digits of the exponent $\nu_p(n)$ of $p$ in $n$
include no $2$ (this is Rankin's greedy set of positive integers avoiding 3-term geometric
progressions), and let $H_G$ be the set of Hurwitz quaternions whose norm lies in $G$. With
$f(x) = \prod_{i \ge 0} \bigl(1 + x^{-3^i}\bigr)$, the ratio $|H_G \cap S(N)| / |S(N)|$ tends,
as $N \to \infty$, to
$$\frac{6}{\pi^2} \, f(4) \prod_{p > 2} \Bigl( f(p) - \frac{f(p^2)}{p} \Bigr),$$
the product running over the odd primes $p$.

The paper writes this constant as $(f(2^2)/\zeta(2)) \prod_{p > 2} (f(p) - f(p^2)/p)$, using
$1/\zeta(2) = 6/\pi^2$, and gives its value as approximately $0.782643$.

Source: Asada, Fang, Fourakis, Manski, McNew, Miller, Moreland, Yamin, and Zhang, *Avoiding
3-Term Geometric Progressions in Hurwitz Quaternions*, J. Integer Seq. 27 (2024), Article
24.7.7, Theorem 7 (restated as the unnumbered theorem of the introduction). -/
public theorem density_hurwitz_norm_in_rankin_greedy :
    Filter.Tendsto (fun N : ℕ => ρ (𝐒ᴳ 𝐆ʳ) N) Filter.atTop
      (nhds ((∏' i : ℕ, (1 + 1 / (4 : ℝ) ^ (3 ^ i))) * (6 / Real.pi ^ 2) *
        ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
          ((∏' i : ℕ, (1 + 1 / ((p : ℕ) : ℝ) ^ (3 ^ i))) -
            (∏' i : ℕ, (1 + 1 / (((p : ℕ) : ℝ) ^ 2) ^ (3 ^ i))) / ((p : ℕ) : ℝ)))) := by
  have h := density_hurwitz_norm_valuations_in exponents
  have hp (p : {p : ℕ // p.Prime ∧ 2 < p}) : 1 < ((p : ℕ) : ℝ) := by
    exact_mod_cast p.property.1.one_lt
  have hpSq (p : {p : ℕ // p.Prime ∧ 2 < p}) : 1 < ((p : ℕ) : ℝ) ^ 2 :=
    one_lt_pow₀ (hp p) (by decide)
  simp only [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, exponent_series (by norm_num : 1 < (4 : ℝ)),
    exponent_series (hp _), exponent_series (hpSq _), one_div_mul_eq_div] at h
  rwa [mul_comm (6 / Real.pi ^ 2)] at h

end MetaMathlibExt
