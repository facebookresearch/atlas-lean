/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuples
import Mathlib.Data.Nat.Choose.Sum

/-!
# Inclusion–exclusion for tuples with at least `r` coprime pairs

This file proves `MetaMathlibExt.at_least_coprime_pairs_inclusion_exclusion_general`: for every
`k` and every `r ≥ 1`, the indicator that a tuple `n : Fin k → ℕ` has at least `r` coprime pairs
is the sum over `j ≥ r` of `(-1)^(j-r) C(j-1, r-1)` times the number of `j`-element sets of
pairs along which the tuple is coprime. `MetaMathlibExt.at_least_coprime_pairs_inclusion_exclusion`
states the same identity for `k ≥ 2`.
-/

open Finset

namespace MetaMathlibExt

public section

namespace AtLeastCoprimePairs

-- The coefficient left after exchanging the sums: for `1 ≤ r ≤ j`,
-- `∑_{u=r}^{j} (-1)^(j-u) C(j, u) = (-1)^(j-r) C(j-1, r-1)`.
private lemma sum_Icc_neg_one_pow_choose {r j : ℕ} (hr : 1 ≤ r) (hrj : r ≤ j) :
    ∑ u ∈ Icc r j, (-1 : ℤ) ^ (j - u) * (j.choose u : ℤ) =
      (-1) ^ (j - r) * ((j - 1).choose (r - 1) : ℤ) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = r + i := ⟨j - r, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [show s + 1 + i - (s + 1) = i by omega, show s + 1 + i - 1 = s + i by omega,
    show s + 1 - 1 = s by omega, Nat.choose_symm_add, ← Int.alternating_sum_range_choose_eq_choose]
  refine sum_nbij' (fun u => s + 1 + i - u) (fun t => s + 1 + i - t) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_Icc] at hu
    simp only [mem_range]
    omega
  · intro t ht
    simp only [mem_range] at ht
    simp only [mem_Icc]
    omega
  · intro u hu
    simp only [mem_Icc] at hu
    omega
  · intro t ht
    simp only [mem_range] at ht
    omega
  · intro u hu
    simp only [mem_Icc] at hu
    rw [show s + i + 1 = s + 1 + i by omega, Nat.choose_symm (by omega)]

end AtLeastCoprimePairs

/-- **Inclusion–exclusion for at least $r$ coprime pairs, for tuples of any length.** Let $k$ be a
natural number and $r \ge 1$, and let $n = (n_1, \dots, n_k)$ be a tuple of natural numbers (zero
allowed). Let $\beta'_r(n)$ be $1$ if $\gcd(n_a, n_b) = 1$ for at least $r$ pairs $a < b$, and $0$
otherwise. For a set $E$ of pairs $(a, b)$ with $1 \le a < b \le k$, let $\delta_E(n)$ be $1$ if
$\gcd(n_a, n_b) = 1$ for every $(a, b) \in E$, and $0$ otherwise. Then

$$\beta'_r(n) = \sum_{j=r}^{k(k-1)/2} (-1)^{j-r} \binom{j-1}{r-1} \sum_{|E| = j} \delta_E(n),$$

where the inner sum runs over all sets $E$ of exactly $j$ such pairs. For $k \le 1$ there are no
pairs, and both sides are $0$.

Source: derived here from László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27 (2024),
Article 24.8.5, Lemma 6 (`jis-2024-24.8.5-lem-6`), the case $k \ge 2$ (not read; unverified). -/
public theorem at_least_coprime_pairs_inclusion_exclusion_general {k : ℕ}
    (r : ℕ) (hr : 1 ≤ r) (n : Fin k → ℕ) :
    (if r ≤ coprimePairCount n then 1 else 0 : ℤ) =
      ∑ j ∈ Icc r (k * (k - 1) / 2), (-1 : ℤ) ^ (j - r) * ((j - 1).choose (r - 1) : ℤ) *
        ∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j,
          (coprimalityIndicator E n : ℤ) := by
  have hbound : coprimePairCount n ≤ k * (k - 1) / 2 :=
    (card_filter_le _ _).trans_eq (by simp [Fintype.card_product_filter_lt, Nat.choose_two_right])
  -- The indicator of at least `r` coprime pairs is the sum of those of exactly `u ≥ r`.
  have hsplit : (if r ≤ coprimePairCount n then 1 else 0 : ℤ) =
      ∑ u ∈ Icc r (k * (k - 1) / 2), (if coprimePairCount n = u then 1 else 0 : ℤ) := by
    rw [sum_ite_eq]
    simp [hbound]
  rw [hsplit]
  simp_rw [exactly_coprime_pairs_inclusion_exclusion]
  rw [sum_comm' (t' := Icc r (k * (k - 1) / 2)) (s' := fun j => Icc r j)
    (fun u j => by simp only [mem_Icc]; omega)]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_mul, AtLeastCoprimePairs.sum_Icc_neg_one_pow_choose hr (mem_Icc.mp hj).1]

-- Derived from at_least_coprime_pairs_inclusion_exclusion_general, which holds for every k.
set_option linter.unusedVariables false in
/-- **Inclusion–exclusion for at least $r$ coprime pairs.** Let $k \ge 2$ and $r \ge 1$, and let
$n = (n_1, \dots, n_k)$ be a tuple of natural numbers (zero allowed). Let $\beta'_r(n)$ be $1$ if
$\gcd(n_a, n_b) = 1$ for at least $r$ pairs $a < b$, and $0$ otherwise. For a set $E$ of pairs
$(a, b)$ with $1 \le a < b \le k$, let $\delta_E(n)$ be $1$ if $\gcd(n_a, n_b) = 1$ for every
$(a, b) \in E$, and $0$ otherwise. Then

$$\beta'_r(n) = \sum_{j=r}^{k(k-1)/2} (-1)^{j-r} \binom{j-1}{r-1} \sum_{|E| = j} \delta_E(n),$$

where the inner sum runs over all sets $E$ of exactly $j$ such pairs.

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Lemma 6 (`jis-2024-24.8.5-lem-6`). -/
@[nolint unusedArguments]
public theorem at_least_coprime_pairs_inclusion_exclusion {k : ℕ} (hk : 2 ≤ k)
    (r : ℕ) (hr : 1 ≤ r) (n : Fin k → ℕ) :
    (if r ≤ coprimePairCount n then 1 else 0 : ℤ) =
      ∑ j ∈ Icc r (k * (k - 1) / 2), (-1 : ℤ) ^ (j - r) * ((j - 1).choose (r - 1) : ℤ) *
        ∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j,
          (coprimalityIndicator E n : ℤ) :=
  at_least_coprime_pairs_inclusion_exclusion_general r hr n

end

end MetaMathlibExt
