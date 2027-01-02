/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.ArithmeticFunction.CoprimalityDensityIndependentSet
public import MathlibExt.NumberTheory.ArithmeticFunction.CoprimalityIndicatorMultiplicativity
public import MathlibExt.NumberTheory.ArithmeticFunction.PairwiseNonCoprimeDensity
public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuples
public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesCoprimalityDensityEqVertexCoverProduct
public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesExactlyCoprimePairsCountAsymp

/-!
# Asymptotic count of tuples with at least `r` coprime pairs

This file proves `MetaMathlibExt.at_least_coprime_pairs_count_asymp`: for `k ≥ 2` and `r ≥ 1`
there is a constant `C` such that for every `N ≥ 2` the number of tuples `n ∈ {1, …, N}^k` with
at least `r` coprime pairs differs from `C'_{k,r} N^k` by at most `C N^(k-1) (log N)^(k-1)`,
where `C'_{k,r}` is the alternating combination of the coprimality densities `A_E` with
coefficients `(-1)^(j-r) binom(j-1, r-1)`.

The proof is a downward induction on `r`. For `r > k(k-1)/2` both the count and the constant
vanish. Otherwise the tuples with at least `r` coprime pairs split into those with exactly `r`
and those with at least `r + 1`, and Pascal's rule
`binom(j-1, r-1) = binom(j, r) - binom(j-1, r)` splits `C'_{k,r}` as `C_{k,r} + C'_{k,r+1}`,
where `C_{k,r}` is the constant of `exactly_coprime_pairs_count_asymp`.

## References

* László Tóth, *On the Asymptotic Density of k-tuples of Positive Integers with Pairwise
  Non-Coprime Components*, Journal of Integer Sequences 27 (2024), Article 24.8.5, Theorem 11.
-/

open Finset

namespace MetaMathlibExt

@[expose] public section

section Helpers

namespace AtLeastCoprimePairsCountAsymp

/-- Pascal's rule in the form used to split the coefficients `(-1)^(j-r) binom(j-1, r-1)`. -/
private lemma coeff_step {r j : ℕ} (hr : 1 ≤ r) (hj : r ≤ j) :
    (-1 : ℝ) ^ (j - r) * ((j - 1).choose (r - 1) : ℝ) =
      (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) +
        (-1 : ℝ) ^ (j - (r + 1)) * ((j - 1).choose (r + 1 - 1) : ℝ) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rcases eq_or_lt_of_le hj with rfl | hlt
  · simp
  · obtain ⟨t, rfl⟩ : ∃ t, j = r + 1 + t + 1 := ⟨j - r - 2, by omega⟩
    rw [show r + 1 + t + 1 - (r + 1) = t + 1 by omega,
      show r + 1 + t + 1 - (r + 1 + 1) = t by omega,
      show r + 1 + t + 1 - 1 = r + 1 + t by omega, show r + 1 - 1 = r by omega,
      show r + 1 + 1 - 1 = r + 1 by omega, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

/-- The constant `C'_{k,r}` splits as `C_{k,r} + C'_{k,r+1}`. -/
private lemma const_step {M r : ℕ} (hr : 1 ≤ r) (S : ℕ → ℝ) :
    ∑ j ∈ Icc r M, (-1 : ℝ) ^ (j - r) * ((j - 1).choose (r - 1) : ℝ) * S j =
      ∑ j ∈ Icc r M, (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) * S j +
        ∑ j ∈ Icc (r + 1) M,
          (-1 : ℝ) ^ (j - (r + 1)) * ((j - 1).choose (r + 1 - 1) : ℝ) * S j := by
  have hzero : ∑ j ∈ Icc (r + 1) M,
        (-1 : ℝ) ^ (j - (r + 1)) * ((j - 1).choose (r + 1 - 1) : ℝ) * S j =
      ∑ j ∈ Icc r M, (-1 : ℝ) ^ (j - (r + 1)) * ((j - 1).choose (r + 1 - 1) : ℝ) * S j := by
    apply sum_subset (Icc_subset_Icc_left (Nat.le_succ r))
    intro j hj hj'
    have hjr : j = r := by
      simp only [mem_Icc] at hj hj'
      omega
    subst hjr
    simp [Nat.choose_eq_zero_of_lt (show j - 1 < j by omega)]
  rw [hzero, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [coeff_step hr (mem_Icc.mp hj).1]
  ring

/-- Tuples with at least `r` coprime pairs: exactly `r`, or at least `r + 1`. -/
private lemma card_step {k N : ℕ} (r : ℕ) :
    (((Fintype.piFinset (fun _ : Fin k => Icc 1 N)).filter
        fun n => r ≤ coprimePairCount n).card : ℝ) =
      ((Fintype.piFinset (fun _ : Fin k => Icc 1 N)).filter
        fun n => coprimePairCount n = r).card +
      ((Fintype.piFinset (fun _ : Fin k => Icc 1 N)).filter
        fun n => r + 1 ≤ coprimePairCount n).card := by
  have h : ((Fintype.piFinset (fun _ : Fin k => Icc 1 N)).filter
        fun n => r ≤ coprimePairCount n).card =
      ((Fintype.piFinset (fun _ : Fin k => Icc 1 N)).filter
        fun n => coprimePairCount n = r).card +
      ((Fintype.piFinset (fun _ : Fin k => Icc 1 N)).filter
        fun n => r + 1 ≤ coprimePairCount n).card := by
    simp only [card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> omega
  exact_mod_cast h

/-- A `k`-tuple has at most `k(k-1)/2` coprime pairs. -/
private lemma coprimePairCount_le {k : ℕ} (n : Fin k → ℕ) :
    coprimePairCount n ≤ k * (k - 1) / 2 := by
  calc coprimePairCount n ≤ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).card :=
        card_filter_le _ _
    _ = k * (k - 1) / 2 := by simp [Fintype.card_product_filter_lt, Nat.choose_two_right]

private lemma abs_add_sub_le {a b c d x e₁ e₂ : ℝ} (h₁ : |a - c * x| ≤ e₁)
    (h₂ : |b - d * x| ≤ e₂) : |a + b - (c + d) * x| ≤ e₁ + e₂ := by
  calc |a + b - (c + d) * x| = |(a - c * x) + (b - d * x)| := by ring_nf
    _ ≤ |a - c * x| + |b - d * x| := abs_add_le _ _
    _ ≤ e₁ + e₂ := add_le_add h₁ h₂

end AtLeastCoprimePairsCountAsymp

end Helpers

open AtLeastCoprimePairsCountAsymp in
/-- **Asymptotic count of $k$-tuples with at least $r$ coprime pairs.** Let $k \ge 2$ and
$r \ge 1$. For a set $E$ of pairs $(a, b)$ with $1 \le a < b \le k$, let $A_E$ be the coprimality
density of the graph on $\{1, \dots, k\}$ with edge set $E$, and put
$$C'_{k,r} = \sum_{j=r}^{k(k-1)/2} (-1)^{j-r} \binom{j-1}{r-1} \sum_{|E| = j} A_E,$$
where the inner sum runs over all sets $E$ of exactly $j$ such pairs. Then there is a real
constant $C$ such that for every integer $N \ge 2$, the number of tuples
$(n_1, \dots, n_k) \in \{1, \dots, N\}^k$ with $\gcd(n_a, n_b) = 1$ for at least $r$ pairs
$a < b$ differs from $C'_{k,r} N^k$ by at most $C N^{k-1} (\log N)^{k-1}$.

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Theorem 11 (`jis-2024-24.8.5-thm-11`). -/
public theorem at_least_coprime_pairs_count_asymp {k : ℕ} (hk : 2 ≤ k) (r : ℕ)
    (hr : 1 ≤ r) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |((Fintype.piFinset (fun _ : Fin k => Icc 1 N)).filter
            fun n => r ≤ coprimePairCount n).card -
          (∑ j ∈ Icc r (k * (k - 1) / 2), (-1 : ℝ) ^ (j - r) * ((j - 1).choose (r - 1) : ℝ) *
            ∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j,
              coprimalityDensity E) * (N : ℝ) ^ k|
        ≤ C * (N : ℝ) ^ (k - 1) * Real.log N ^ (k - 1)
    := by
  have key : ∀ d r : ℕ, 1 ≤ r → k * (k - 1) / 2 + 1 ≤ r + d → ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |((Fintype.piFinset (fun _ : Fin k => Icc 1 N)).filter
            fun n => r ≤ coprimePairCount n).card -
          (∑ j ∈ Icc r (k * (k - 1) / 2), (-1 : ℝ) ^ (j - r) * ((j - 1).choose (r - 1) : ℝ) *
            ∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j,
              coprimalityDensity E) * (N : ℝ) ^ k|
        ≤ C * (N : ℝ) ^ (k - 1) * Real.log N ^ (k - 1) := by
    intro d
    induction d with
    | zero =>
      intro r _ hrd
      refine ⟨0, fun N _ => ?_⟩
      have hA : ((Fintype.piFinset (fun _ : Fin k => Icc 1 N)).filter
          fun n => r ≤ coprimePairCount n) = ∅ := by
        rw [filter_eq_empty_iff]
        intro n _
        have := coprimePairCount_le n
        omega
      have hI : Icc r (k * (k - 1) / 2) = ∅ := Icc_eq_empty (by omega)
      simp [hA, hI]
    | succ d ih =>
      intro r hr hrd
      obtain ⟨C₁, hC₁⟩ := ih (r + 1) (by omega) (by omega)
      obtain ⟨C₂, hC₂⟩ := exactly_coprime_pairs_count_asymp hk r
      refine ⟨C₂ + C₁, fun N hN => ?_⟩
      have hS := const_step (M := k * (k - 1) / 2) hr fun j =>
        ∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j,
          coprimalityDensity E
      rw [card_step r, hS]
      exact (abs_add_sub_le (hC₂ N hN) (hC₁ N hN)).trans_eq (by ring)
  exact key (k * (k - 1) / 2 + 1) r hr (by omega)

end

end MetaMathlibExt
