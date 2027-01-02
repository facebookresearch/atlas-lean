/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw

import Mathlib.Data.Nat.Choose.Vandermonde
import MathlibExt.Data.Finset.PowersetCardOverlap
import MathlibExt.Data.Nat.Choose.HockeyStickConvolution

/-!
# The hypergeometric distribution

Draw `n` items without replacement from an urn of `N` items, `K` of which are marked. The
number of marked items drawn has the hypergeometric law
`h(k) = C(K, k) C(N - K, n - k) / C(N, n)` for `0 ≤ k ≤ n` (and `0` for `k > n`).

## Main definitions

* `ProbabilityTheory.hypergeometricReal N K n k`: the real-valued mass function `h(k)`.
* `ProbabilityTheory.hypergeometric N K n hK hn`: the hypergeometric law as a `PMF ℕ`.

## Main results

* `HasLaw.card_inter_hypergeometric`: counting marked items in a uniform `n`-element subset
  gives the hypergeometric law.
* `sum_hypergeometricReal`: `∑ k ≤ n, h(k) = 1` (Vandermonde's identity,
  `Nat.add_choose_eq`).
* `sum_mul_hypergeometricReal`: the mean is `n K / N` (for `N > 0`).
* `sum_mul_sub_one_mul_hypergeometricReal`: the second factorial moment is
  `n (n - 1) K (K - 1) / (N (N - 1))` (for `N > 1`).
* `sum_sq_sub_mean_mul_hypergeometricReal`: the variance is `n K (N - K) (N - n) / (N² (N - 1))`
  (for `N > 1`).
* `sum_mul_sub_mul_hypergeometricReal`: the mixed moment `E[X (n - X)]` is
  `n (n - 1) K (N - K) / (N (N - 1))` (for `N > 1`).
* `sum_hypergeometricReal_marked`: summed over the number `K` of marked items, the probability
  of drawing `k ≤ n` marked items is `(N + 1) / (n + 1)` (from
  `Nat.sum_range_choose_mul_choose_sub`, Graham, Knuth and Patashnik's Eq. (5.26)).

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
  Wiley (1968), §II.6.
* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley
  (1994), Eq. (5.26).
-/

@[expose] public section

open Finset

namespace ProbabilityTheory

/-- The hypergeometric mass function: the probability `C(K, k) C(N - K, n - k) / C(N, n)` of
drawing exactly `k` marked items in `n` draws without replacement from `N` items of which `K`
are marked; it is `0` for `k > n`. The parameter domain is `K ≤ N`, `n ≤ N`; outside it the
value is not a probability (`N - K` truncates, and `C(N, n) = 0` makes it `0` for `n > N`). -/
noncomputable def hypergeometricReal (N K n k : ℕ) : ℝ :=
  if k ≤ n then (K.choose k * (N - K).choose (n - k) : ℝ) / N.choose n else 0

/-- The hypergeometric mass function is nonnegative. -/
theorem hypergeometricReal_nonneg (N K n k : ℕ) : 0 ≤ hypergeometricReal N K n k := by
  unfold hypergeometricReal
  split_ifs <;> positivity

/-- **Binomial formula for the hypergeometric function when $k \le n$.** For natural numbers
$N, K, n, k$ with $k \le n$, the value of `hypergeometricReal N K n k` is
$\binom{K}{k}\binom{N-K}{n-k}/\binom{N}{n}$, with subtraction in $\mathbb N$ and division in
$\mathbb R$ (where $x/0=0$). When $K \le N$ and $n \le N$, this is the probability of drawing
exactly $k$ marked items in $n$ draws without replacement from $N$ items, of which $K$ are marked.
Outside these parameter bounds it is only a numerical extension. -/
theorem hypergeometricReal_of_le {N K n k : ℕ} (hk : k ≤ n) :
    hypergeometricReal N K n k = (K.choose k * (N - K).choose (n - k) : ℝ) / N.choose n := by
  simp only [hypergeometricReal, ite_eq_left hk]

/-- The hypergeometric mass function vanishes above the number of draws. -/
theorem hypergeometricReal_of_lt {N K n k : ℕ} (h : n < k) : hypergeometricReal N K n k = 0 := by
  simp [hypergeometricReal, not_le.2 h]

/-- The hypergeometric mass function vanishes above the number of marked items. -/
theorem hypergeometricReal_of_lt' {N K n k : ℕ} (h : K < k) :
    hypergeometricReal N K n k = 0 := by
  simp [hypergeometricReal, Nat.choose_eq_zero_of_lt h]

/-- Vandermonde's identity in the form `∑ₖ C(K, k) C(N - K, n - k) = C(N, n)`. -/
private lemma sum_choose_mul_choose {N K : ℕ} (hK : K ≤ N) (n : ℕ) :
    ∑ k ∈ range (n + 1), K.choose k * (N - K).choose (n - k) = N.choose n := by
  have h := Nat.add_choose_eq K (N - K) n
  rw [Nat.add_sub_cancel' hK, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => K.choose i * (N - K).choose j)] at h
  exact h.symm

/-- The first-moment identity `(∑ₖ k C(K, k) C(N - K, n - k)) N = n K C(N, n)`. -/
private lemma sum_mul_choose_mul_choose {N K : ℕ} (hK : K ≤ N) (n : ℕ) :
    (∑ k ∈ range (n + 1), k * (K.choose k * (N - K).choose (n - k))) * N =
      n * K * N.choose n := by
  rcases n with _ | n
  · simp
  rcases K with _ | K
  · rw [Finset.sum_eq_zero fun k _ => by rcases k with _ | k <;> simp]
    simp
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have hterm : ∀ k ∈ range (n + 1), (k + 1) * ((K + 1).choose (k + 1) *
      (N + 1 - (K + 1)).choose (n + 1 - (k + 1))) =
      (K + 1) * (K.choose k * (N - K).choose (n - k)) := by
    intro k _
    rw [Nat.add_sub_add_right, Nat.add_sub_add_right, ← mul_assoc, mul_comm (k + 1),
      ← Nat.add_one_mul_choose_eq, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_choose_mul_choose (by omega : K ≤ N) n]
  have := Nat.add_one_mul_choose_eq N n
  rw [zero_mul, add_zero]
  calc (K + 1) * N.choose n * (N + 1) = (K + 1) * ((N + 1) * N.choose n) := by ring
    _ = (n + 1) * (K + 1) * (N + 1).choose (n + 1) := by rw [this]; ring

/-- For any weights `f : ℕ → ℝ`, the `f`-weighted sum of the values `hypergeometricReal N K n k`
over `0 ≤ k ≤ n` is `(∑ₖ f k C(K, k) C(N - K, n - k)) / C(N, n)`. -/
private lemma sum_mul_hypergeometricReal_eq (f : ℕ → ℝ) (N K n : ℕ) :
    ∑ k ∈ range (n + 1), f k * hypergeometricReal N K n k =
      (∑ k ∈ range (n + 1), f k * (K.choose k * (N - K).choose (n - k) : ℝ)) / N.choose n := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hypergeometricReal_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  ring

/-- **Normalization.** For `K ≤ N` and `n ≤ N` the hypergeometric probabilities sum to one;
this is Vandermonde's identity `∑ₖ C(K, k) C(N - K, n - k) = C(N, n)`. -/
theorem sum_hypergeometricReal {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) :
    ∑ k ∈ range (n + 1), hypergeometricReal N K n k = 1 := by
  have hpos : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos hn
  have h := sum_mul_hypergeometricReal_eq (fun _ => 1) N K n
  simp only [one_mul] at h
  rw [h, div_eq_one_iff_eq hpos.ne']
  exact_mod_cast sum_choose_mul_choose hK n

/-- **Mean.** For `0 < N`, `K ≤ N` and `n ≤ N` the hypergeometric law has mean `n K / N`. -/
theorem sum_mul_hypergeometricReal {N K n : ℕ} (hN : 0 < N) (hK : K ≤ N) (hn : n ≤ N) :
    ∑ k ∈ range (n + 1), (k : ℝ) * hypergeometricReal N K n k = n * K / N := by
  have hpos : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos hn
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h : (∑ k ∈ range (n + 1), (k * (K.choose k * (N - K).choose (n - k)) : ℝ)) * N =
      n * K * N.choose n := by exact_mod_cast sum_mul_choose_mul_choose hK n
  rw [sum_mul_hypergeometricReal_eq (fun k => (k : ℝ)) N K n,
    div_eq_div_iff hpos.ne' hNpos.ne', h]

/-- The second-factorial-moment identity
`(∑ₖ k (k - 1) C(K, k) C(N - K, n - k)) N (N - 1) = n (n - 1) K (K - 1) C(N, n)`. -/
private lemma sum_descFactorial_mul_choose_mul_choose {N K : ℕ} (hK : K ≤ N) (n : ℕ) :
    (∑ k ∈ range (n + 1), k * (k - 1) * (K.choose k * (N - K).choose (n - k))) * (N * (N - 1)) =
      n * (n - 1) * (K * (K - 1)) * N.choose n := by
  rcases n with _ | _ | n
  · simp
  · simp [Finset.sum_range_succ]
  rcases K with _ | _ | K
  · rw [Finset.sum_eq_zero fun k _ => by rcases k with _ | k <;> simp]
    simp
  · rw [Finset.sum_eq_zero fun k _ => by
      rcases k with _ | _ | k
      · simp
      · simp
      · simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]]
    simp
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hterm : ∀ k ∈ range (n + 1), (k + 1 + 1) * (k + 1 + 1 - 1) *
      ((K + 1 + 1).choose (k + 1 + 1) * (N + 2 - (K + 1 + 1)).choose (n + 1 + 1 - (k + 1 + 1))) =
      (K + 1 + 1) * (K + 1) * (K.choose k * (N - K).choose (n - k)) := by
    intro k _
    have h1 := Nat.add_one_mul_choose_eq K k
    have h2 := Nat.add_one_mul_choose_eq (K + 1) (k + 1)
    rw [Nat.add_sub_cancel, show N + 2 - (K + 1 + 1) = N - K by omega, Nat.add_sub_add_right,
      Nat.add_sub_add_right]
    calc (k + 1 + 1) * (k + 1) * ((K + 1 + 1).choose (k + 1 + 1) * (N - K).choose (n - k))
        = ((K + 1 + 1).choose (k + 1 + 1) * (k + 1 + 1)) * (k + 1) *
            (N - K).choose (n - k) := by ring
      _ = (K + 1 + 1) * ((K + 1).choose (k + 1) * (k + 1)) * (N - K).choose (n - k) := by
          rw [← h2]; ring
      _ = _ := by rw [← h1]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_mul_choose (by omega : K ≤ N) n]
  have h3 := Nat.add_one_mul_choose_eq N n
  have h4 := Nat.add_one_mul_choose_eq (N + 1) (n + 1)
  have key : (N + 1 + 1) * (N + 1) * N.choose n =
      (N + 1 + 1).choose (n + 1 + 1) * (n + 1 + 1) * (n + 1) := by
    rw [mul_assoc, h3, ← mul_assoc, h4]
  simp only [mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
  calc (K + 1 + 1) * (K + 1) * N.choose n * ((N + 2) * (N + 1))
      = (K + 1 + 1) * (K + 1) * ((N + 1 + 1) * (N + 1) * N.choose n) := by ring
    _ = _ := by rw [key]; ring

/-- **Second factorial moment.** For `1 < N`, `K ≤ N` and `n ≤ N` the hypergeometric law has
`E[X (X - 1)] = n (n - 1) K (K - 1) / (N (N - 1))`. -/
theorem sum_mul_sub_one_mul_hypergeometricReal {N K n : ℕ} (hN : 1 < N) (hK : K ≤ N)
    (hn : n ≤ N) :
    ∑ k ∈ range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * hypergeometricReal N K n k =
      n * (n - 1) * (K * (K - 1)) / (N * (N - 1)) := by
  have hpos : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos hn
  have hNpos : (0 : ℝ) < N * (N - 1) := by
    have : (1 : ℝ) < N := by exact_mod_cast hN
    nlinarith
  have hcast : ∀ m : ℕ, (m : ℝ) * ((m - 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := fun m => by
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel]; push_cast; ring
  have h := sum_descFactorial_mul_choose_mul_choose hK n
  have h' : (∑ k ∈ range (n + 1), (k : ℝ) * ((k : ℝ) - 1) *
      (K.choose k * (N - K).choose (n - k) : ℝ)) * (N * (N - 1)) =
      n * (n - 1) * (K * (K - 1)) * N.choose n := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h
    simpa only [Nat.cast_mul, Nat.cast_sum, hcast] using this
  rw [sum_mul_hypergeometricReal_eq (fun k => (k : ℝ) * ((k : ℝ) - 1)) N K n,
    div_eq_div_iff hpos.ne' hNpos.ne', h']

/-- **Variance.** For `1 < N`, `K ≤ N` and `n ≤ N` the hypergeometric law has variance
`n K (N - K) (N - n) / (N² (N - 1))`. -/
theorem sum_sq_sub_mean_mul_hypergeometricReal {N K n : ℕ} (hN : 1 < N) (hK : K ≤ N)
    (hn : n ≤ N) :
    ∑ k ∈ range (n + 1), ((k : ℝ) - n * K / N) ^ 2 * hypergeometricReal N K n k =
      n * K * ((N : ℝ) - K) * ((N : ℝ) - n) / ((N : ℝ) ^ 2 * ((N : ℝ) - 1)) := by
  have h0 := sum_hypergeometricReal hK hn
  have h1 := sum_mul_hypergeometricReal (by omega) hK hn
  have h2 := sum_mul_sub_one_mul_hypergeometricReal hN hK hn
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : N ≠ 1))
  have hexp : ∀ k ∈ range (n + 1), ((k : ℝ) - n * K / N) ^ 2 * hypergeometricReal N K n k =
      (k : ℝ) * ((k : ℝ) - 1) * hypergeometricReal N K n k +
        (1 - 2 * (n * K / N)) * ((k : ℝ) * hypergeometricReal N K n k) +
          (n * K / N) ^ 2 * hypergeometricReal N K n k := fun k _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h0, h1, h2]
  field_simp
  ring

/-- **Mixed moment.** For `1 < N`, `K ≤ N` and `n ≤ N`, the mean product of the numbers of
marked and unmarked items drawn is `E[X (n - X)] = n (n - 1) K (N - K) / (N (N - 1))`. -/
theorem sum_mul_sub_mul_hypergeometricReal {N K n : ℕ} (hN : 1 < N) (hK : K ≤ N)
    (hn : n ≤ N) :
    ∑ k ∈ range (n + 1), (k : ℝ) * ((n : ℝ) - k) * hypergeometricReal N K n k =
      n * (n - 1) * (K * ((N : ℝ) - K)) / (N * (N - 1)) := by
  have h1 := sum_mul_hypergeometricReal (by omega) hK hn
  have h2 := sum_mul_sub_one_mul_hypergeometricReal hN hK hn
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : N ≠ 1))
  have hexp : ∀ k ∈ range (n + 1), (k : ℝ) * ((n : ℝ) - k) * hypergeometricReal N K n k =
      ((n : ℝ) - 1) * ((k : ℝ) * hypergeometricReal N K n k) -
        (k : ℝ) * ((k : ℝ) - 1) * hypergeometricReal N K n k := fun k _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  field_simp
  ring

/-- **Summing over the number of marked items.** For `k ≤ n ≤ N`, the probabilities of drawing
`k` marked items in `n` draws from `N` items, summed over the number `K` of marked items, give
`∑_{K ≤ N} C(K, k) C(N - K, n - k) / C(N, n) = (N + 1) / (n + 1)`. -/
theorem sum_hypergeometricReal_marked {N n k : ℕ} (hk : k ≤ n) (hn : n ≤ N) :
    ∑ K ∈ range (N + 1), hypergeometricReal N K n k = (N + 1) / (n + 1) := by
  have hpos : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos hn
  simp_rw [hypergeometricReal_of_le hk, ← Finset.sum_div]
  have h := Nat.sum_range_choose_mul_choose_sub N k (n - k)
  rw [show k + (n - k) + 1 = n + 1 by omega] at h
  have h' : (∑ K ∈ range (N + 1), ((K.choose k : ℕ) : ℝ) * ((N - K).choose (n - k) : ℕ)) =
      ((N + 1).choose (n + 1) : ℕ) := by exact_mod_cast h
  rw [h', div_eq_div_iff hpos.ne' (by positivity)]
  have := Nat.add_one_mul_choose_eq N n
  have h2 : ((N + 1 : ℕ) : ℝ) * (N.choose n : ℕ) = ((N + 1).choose (n + 1) : ℕ) * (n + 1 : ℕ) := by
    exact_mod_cast this
  push_cast at h2 ⊢
  linarith

/-- The hypergeometric law on `ℕ` with population size `N`, `K ≤ N` marked items, and
`n ≤ N` draws without replacement. -/
noncomputable def hypergeometric (N K n : ℕ) (hK : K ≤ N) (hn : n ≤ N) : PMF ℕ :=
  PMF.ofFinset (fun k => ENNReal.ofReal (hypergeometricReal N K n k)) (range (n + 1))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hypergeometricReal_nonneg N K n k,
        sum_hypergeometricReal hK hn, ENNReal.ofReal_one])
    (fun k hk => by
      rw [hypergeometricReal_of_lt (by simpa [Nat.lt_succ_iff] using hk), ENNReal.ofReal_zero])

/-- The mass of `k` under `hypergeometric N K n` is `hypergeometricReal N K n k`. -/
theorem hypergeometric_apply {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) (k : ℕ) :
    hypergeometric N K n hK hn k = ENNReal.ofReal (hypergeometricReal N K n k) := rfl

open MeasureTheory in
/-- **Marked items in a uniform random sample.** Let a finite type with decidable equality
represent a population of $N$ items, of which the $K$ elements of $M$ are marked. Suppose that
under a measure $P$ the random set $S$ is uniform on the $n$-element subsets, where
$n \in \mathbb{N}$ and $n \le N$. Then $|S \cap M|$ has the hypergeometric law: for
$\max(0,n+K-N) \le k \le \min(n,K)$, its mass at $k$ is
$\binom{K}{k}\binom{N-K}{n-k}/\binom{N}{n}$, and at every other natural number it is zero.
This includes the empty population, for which the only sample is empty.

Source: [C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd revised edition,
American Mathematical Society, 1997
(§5.1, hypergeometric distribution, p. 193)][grinstead1997probability] (not read; unverified). -/
theorem HasLaw.card_inter_hypergeometric {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype α] [DecidableEq α] {S : Ω → Finset α} {n : ℕ}
    (hS : HasLaw S (Measure.uniformOfFinset (univ.powersetCard n)) P)
    (M : Finset α) (hn : n ≤ Fintype.card α) :
    HasLaw (fun ω ↦ (S ω ∩ M).card)
      (hypergeometric (Fintype.card α) M.card n (card_le_univ M) hn).toMeasure P := by
  refine HasLaw.fun_comp (Y := fun s : Finset α ↦ (s ∩ M).card)
    ⟨(measurable_of_countable _).aemeasurable, ?_⟩ hS
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k),
    Measure.uniformOfFinset_apply, card_powersetCard, card_univ,
    PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k), hypergeometric_apply]
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  by_cases hk : k ≤ n
  · rw [card_filter_powersetCard_inter_eq_choose (subset_univ M) hk, card_univ,
      hypergeometricReal_of_le hk, ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.choose_pos hn),
      ← Nat.cast_mul, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  · have hempty : (univ.powersetCard n).filter (fun s : Finset α ↦ (s ∩ M).card = k) = ∅ := by
      refine filter_eq_empty_iff.mpr fun s hs heq ↦ hk ?_
      rw [← heq, ← (mem_powersetCard.mp hs).2]
      exact card_le_card inter_subset_left
    rw [hempty, card_empty, Nat.cast_zero, ENNReal.zero_div,
      hypergeometricReal_of_lt (not_le.mp hk), ENNReal.ofReal_zero]

end ProbabilityTheory
