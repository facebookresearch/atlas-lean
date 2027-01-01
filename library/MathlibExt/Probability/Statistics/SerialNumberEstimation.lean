/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import MathlibExt.Probability.Causality.CausalIdentification
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Field.Basic

/-!
# Estimating N from a uniform k-subset of 1, …, N, with 1 ≤ k ≤ N: two unbiased estimators

A sample of $k$ serial numbers is drawn without replacement from $1, \dots, N$, all subsets of size
$k$ being equally likely, with $k \ge 1$ and $N \ge k$. How can $N$ be estimated from the sample?
Throughout, an expectation is the average over the $\binom{N}{k}$ subsets $S$ of $\{1, \dots, N\}$
with $k$ elements; $M$ is the largest element of $S$ and $\bar S$ the mean of its elements.

* `card_largest_eq`: for $k \ge 1$ and $1 \le m \le N$, exactly $\binom{m - 1}{k - 1}$ of the
  $k$-subsets of $\{1, \dots, N\}$ have largest element $m$.
* `largest_estimator`: for a uniform $k$-subset of $\{1, \dots, N\}$ with $k \ge 1$ and $N \ge k$,
  $E[M] = k(N + 1)/(k + 1)$, and $(1 + 1/k)M - 1$ is unbiased for $N$ with variance
  $(N - k)(N + 1)/(k(k + 2))$.
* `mean_estimator`: for a uniform $k$-subset of $\{1, \dots, N\}$ with $k \ge 1$ and $N \ge k$,
  $2\bar S - 1$ is unbiased for $N$ with variance $(N + 1)(N - k)/(3k)$.
* `largest_estimator_unique`: for $k \ge 1$, among functions $g$ of the largest element, if the
  average of $g(M)$ over the $k$-subsets of $\{1, \dots, N\}$ is $N$ for every $N \ge k$, then
  $g(m) = (1 + 1/k)m - 1$ for every integer $m \ge k$.

**Reading.** The sample $\{1, 2, 3, 60\}$ gives $(1 + 1/4) \cdot 60 - 1 = 74$ from the largest
serial, and $2 \cdot 66/4 - 1 = 32$ from the mean, less than the serial $60$ seen. The variance of
the first estimator is $3/(k + 2)$ times that of the second, at most $1$ for $k \ge 1$, as a test
states.

## References

* L. A. Goodman, *Serial number analysis*, Journal of the American Statistical Association 47
  (1952).
* J. Neyman, *On the application of probability theory to agricultural experiments* (1923);
  translated by D. M. Dabrowska and T. P. Speed, Statistical Science 5(4) (1990), 465–472.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.SerialNumberEstimation

open Finset Function MathlibExt.Probability.Causality
open scoped BigOperators

-- The number of samples of `k` serials among `1, …, N`.
private theorem card_samples (k N : ℕ) : #((Icc 1 N).powersetCard k) = N.choose k := by
  rw [card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]

-- The samples whose largest serial is at most `m ≤ N` are the samples among `1, …, m`.
private theorem filter_sup_le {k N m : ℕ} (hmN : m ≤ N) :
    ((Icc 1 N).powersetCard k).filter (fun S => S.sup id ≤ m) = (Icc 1 m).powersetCard k := by
  ext S
  simp only [mem_filter, mem_powersetCard, Finset.sup_le_iff, id]
  constructor
  · rintro ⟨⟨hS, hk⟩, hm⟩
    refine ⟨fun x hx => ?_, hk⟩
    have := mem_Icc.1 (hS hx)
    exact mem_Icc.2 ⟨this.1, hm x hx⟩
  · rintro ⟨hS, hk⟩
    refine ⟨⟨fun x hx => ?_, hk⟩, fun x hx => (mem_Icc.1 (hS hx)).2⟩
    have := mem_Icc.1 (hS hx)
    exact mem_Icc.2 ⟨this.1, this.2.trans hmN⟩

/-- **For $k \ge 1$ and $1 \le m \le N$, exactly $\binom{m - 1}{k - 1}$ of the $k$-subsets of
$\{1, \dots, N\}$ have largest element $m$.** Let $k \ge 1$, $m \ge 1$ and $N \ge m$ be natural
numbers. Then the number of subsets of $\{1, \dots, N\}$ with $k$ elements whose largest element is
$m$ is $\binom{m - 1}{k - 1}$.

Source: the law of the largest serial in L. A. Goodman, *Serial number analysis*, Journal of the
American Statistical Association 47 (1952); written here as a count of subsets. -/
theorem card_largest_eq {k N m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hmN : m ≤ N) :
    #{S ∈ (Icc 1 N).powersetCard k | S.sup id = m} = (m - 1).choose (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  -- The samples with largest serial at most `n + 1` are those with largest serial `n + 1` and
  -- those with largest serial at most `n`.
  have hsplit : ((Icc 1 N).powersetCard (j + 1)).filter (fun S => S.sup id ≤ n + 1) =
      ((Icc 1 N).powersetCard (j + 1)).filter (fun S => S.sup id = n + 1) ∪
        ((Icc 1 N).powersetCard (j + 1)).filter (fun S => S.sup id ≤ n) := by
    ext S
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hS, h⟩
      rcases Nat.lt_or_ge (S.sup id) (n + 1) with h' | h'
      · exact Or.inr ⟨hS, by omega⟩
      · exact Or.inl ⟨hS, by omega⟩
    · rintro (⟨hS, h⟩ | ⟨hS, h⟩) <;> exact ⟨hS, by omega⟩
  have hdisj : Disjoint (((Icc 1 N).powersetCard (j + 1)).filter (fun S => S.sup id = n + 1))
      (((Icc 1 N).powersetCard (j + 1)).filter (fun S => S.sup id ≤ n)) := by
    rw [disjoint_filter]
    intro S _ h1 h2
    omega
  have h := congrArg Finset.card hsplit
  rw [card_union_of_disjoint hdisj, filter_sup_le hmN, filter_sup_le (by omega), card_samples,
    card_samples, Nat.choose_succ_succ] at h
  simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one] at h ⊢
  omega

-- A sum over the samples of a function of the largest serial, by the law of the largest serial.
private theorem sum_largest {k N : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ S ∈ (Icc 1 N).powersetCard k, f (S.sup id) =
      ∑ m ∈ Icc 1 N, f m * ((m - 1).choose (k - 1) : ℝ) := by
  have hmaps : ∀ S ∈ (Icc 1 N).powersetCard k, S.sup id ∈ Icc 1 N := by
    intro S hS
    rw [mem_powersetCard] at hS
    obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < #S)
    have hiI := mem_Icc.1 (hS.1 hi)
    refine mem_Icc.2 ⟨hiI.1.trans (le_sup (f := id) hi), Finset.sup_le fun j hj => ?_⟩
    exact (mem_Icc.1 (hS.1 hj)).2
  rw [← sum_fiberwise_of_maps_to' hmaps]
  refine sum_congr rfl fun m hm => ?_
  have hm' := mem_Icc.1 hm
  rw [sum_const, card_largest_eq hk hm'.1 hm'.2, nsmul_eq_mul, mul_comm]

-- The hockey-stick identity summed from any `a ≤ k`: the terms below `k` vanish.
private theorem hockey {a k : ℕ} (n : ℕ) (hak : a ≤ k) :
    ∑ m ∈ Icc a n, (m.choose k : ℝ) = (n + 1).choose (k + 1) := by
  rw [← Nat.sum_Icc_choose n k, Nat.cast_sum]
  symm
  refine sum_subset (Icc_subset_Icc_left hak) fun m hm hm' => ?_
  rw [mem_Icc] at hm hm'
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

-- Two weighted sums over the values of the largest serial.
private theorem moments_choose (j N : ℕ) :
    ∑ m ∈ Icc 1 N, (m : ℝ) * ((m - 1).choose j : ℝ) = (j + 1) * (N + 1).choose (j + 2) ∧
    ∑ m ∈ Icc 1 N, (m : ℝ) * (m + 1) * ((m - 1).choose j : ℝ) =
      (j + 1) * (j + 2) * (N + 2).choose (j + 3) := by
  have t1 : ∀ m ∈ Icc 1 N, (m : ℝ) * ((m - 1).choose j : ℝ) = (j + 1) * (m.choose (j + 1) : ℝ) := by
    intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := (mem_Icc.1 hm).1; omega⟩
    have e : ((n + 1 : ℕ) : ℝ) * (n.choose j) = ((n + 1).choose (j + 1)) * ((j : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n j
    rw [Nat.add_sub_cancel, e, mul_comm]
  have t2 : ∀ m ∈ Icc 1 N, (m : ℝ) * (m + 1) * ((m - 1).choose j : ℝ) =
      (j + 1) * (j + 2) * ((m + 1).choose (j + 2) : ℝ) := by
    intro m hm
    have e : ((m + 1 : ℕ) : ℝ) * (m.choose (j + 1)) =
        ((m + 1).choose (j + 1 + 1)) * (((j + 1 : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m (j + 1)
    push_cast at e
    rw [mul_comm (m : ℝ), mul_assoc, t1 m hm]
    linear_combination ((j : ℝ) + 1) * e
  refine ⟨?_, ?_⟩
  · rw [sum_congr rfl t1, ← mul_sum, hockey N (by omega : 1 ≤ j + 1)]
  · rw [sum_congr rfl t2, ← mul_sum]
    have hshift := sum_Ico_add' (fun x => ((x.choose (j + 2) : ℕ) : ℝ)) 1 (N + 1) 1
    simp only [Ico_add_one_right_eq_Icc] at hshift
    rw [hshift, hockey (N + 1) (by omega : 1 + 1 ≤ j + 2)]

-- The average over the samples of a quadratic function of the largest serial `M`, written in
-- `M (M + 1)` and `M`.
private theorem expect_quadratic {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) (a b c : ℝ) :
    𝔼 S ∈ (Icc 1 N).powersetCard k,
        (a * (((S.sup id : ℕ) : ℝ) * ((S.sup id : ℕ) + 1)) + b * (S.sup id : ℕ) + c) =
      a * (k * (N + 1) * (N + 2) / (k + 2)) + b * (k * (N + 1) / (k + 1)) + c := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h1, h2⟩ := moments_choose j N
  have hs1 := sum_largest (N := N) hk (fun m => (m : ℝ))
  have hs2 := sum_largest (N := N) hk (fun m => (m : ℝ) * (m + 1))
  simp only [Nat.add_sub_cancel] at hs1 hs2
  rw [h1] at hs1
  rw [h2] at hs2
  rw [expect_eq_sum_div_card, card_samples, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← mul_sum, hs1, hs2, sum_const, card_samples, nsmul_eq_mul]
  have hC : (0 : ℝ) < N.choose (j + 1) := by exact_mod_cast Nat.choose_pos hkN
  have e1 : ((N + 1).choose (j + 2) : ℝ) = ((N : ℝ) + 1) * N.choose (j + 1) / ((j : ℝ) + 2) := by
    have := Nat.add_one_mul_choose_eq N (j + 1)
    rw [eq_div_iff (by positivity)]
    exact_mod_cast this.symm
  have e2 : ((N + 2).choose (j + 3) : ℝ) =
      ((N : ℝ) + 2) * (N + 1).choose (j + 2) / ((j : ℝ) + 3) := by
    have := Nat.add_one_mul_choose_eq (N + 1) (j + 2)
    rw [eq_div_iff (by positivity)]
    exact_mod_cast this.symm
  rw [e2, e1]
  push_cast
  field_simp
  ring

/-- **For a uniform $k$-subset of $\{1, \dots, N\}$ with $k \ge 1$ and $N \ge k$, the estimator
$(1 + 1/k)M - 1$ from the largest element $M$ is unbiased for $N$, with variance
$(N - k)(N + 1)/(k(k + 2))$.** Let $k \ge 1$ and $N \ge k$ be natural numbers; the expectations are
averages over the subsets $S$ of $\{1, \dots, N\}$ with $k$ elements, and $M$ is the largest element
of $S$. Then

1. $E[M] = k(N + 1)/(k + 1)$;
2. $E[(1 + 1/k)M - 1] = N$;
3. $E[((1 + 1/k)M - 1 - N)^2] = (N - k)(N + 1)/(k(k + 2))$.

Source: L. A. Goodman, *Serial number analysis*, Journal of the American Statistical Association 47
(1952); the proof is derived here. -/
theorem largest_estimator {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    𝔼 S ∈ (Icc 1 N).powersetCard k, ((S.sup id : ℕ) : ℝ) = k * (N + 1) / (k + 1) ∧
    𝔼 S ∈ (Icc 1 N).powersetCard k, ((1 + 1 / (k : ℝ)) * (S.sup id : ℕ) - 1) = N ∧
    𝔼 S ∈ (Icc 1 N).powersetCard k, ((1 + 1 / (k : ℝ)) * (S.sup id : ℕ) - 1 - N) ^ 2 =
      ((N : ℝ) - k) * (N + 1) / (k * (k + 2)) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  set P := (Icc 1 N).powersetCard k
  refine ⟨?_, ?_, ?_⟩
  · have h := expect_quadratic hk hkN 0 1 0
    simp only [zero_mul, zero_add, one_mul, add_zero] at h
    exact h
  · rw [expect_congr rfl fun S _ => show (1 + 1 / (k : ℝ)) * (S.sup id : ℕ) - 1 =
        0 * (((S.sup id : ℕ) : ℝ) * ((S.sup id : ℕ) + 1)) + (1 + 1 / (k : ℝ)) * (S.sup id : ℕ) +
          (-1) by ring, expect_quadratic hk hkN]
    field_simp
    ring
  · rw [expect_congr rfl fun S _ => show ((1 + 1 / (k : ℝ)) * (S.sup id : ℕ) - 1 - N) ^ 2 =
        (1 + 1 / (k : ℝ)) ^ 2 * (((S.sup id : ℕ) : ℝ) * ((S.sup id : ℕ) + 1)) +
          (-(1 + 1 / (k : ℝ)) ^ 2 - 2 * (1 + 1 / (k : ℝ)) * (1 + N)) * (S.sup id : ℕ) +
            (1 + N) ^ 2 by ring, expect_quadratic hk hkN]
    field_simp
    ring

-- The sums of the serials and of their squares.
private theorem sums_serials (N : ℕ) :
    ∑ x ∈ Icc 1 N, (x : ℝ) = N * (N + 1) / 2 ∧
    ∑ x ∈ Icc 1 N, (x : ℝ) ^ 2 = N * (N + 1) * (2 * N + 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih.1, ih.2]
    push_cast
    constructor <;> ring

-- The samples of `k` serials are the images of the samples of `k` units of the population whose
-- units are the serials `1, …, N`.
private theorem sum_samples_eq (k N : ℕ) (F : Finset ℕ → ℝ) :
    ∑ S ∈ (Icc 1 N).powersetCard k, F S =
      ∑ T ∈ (univ : Finset (Icc 1 N)).powersetCard k, F (T.map (Embedding.subtype _)) := by
  have hU : (univ : Finset (Icc 1 N)).map (Embedding.subtype _) = Icc 1 N := by
    rw [univ_eq_attach, attach_map_val]
  conv_lhs => rw [← hU, powersetCard_map, sum_map]
  rfl

-- The expectation under complete randomization of an affine function of a statistic.
private theorem randExp_affine {ι : Type*} [Fintype ι] {k : ℕ} (hk : k ≤ Fintype.card ι)
    (a b : ℝ) (f : Finset ι → ℝ) :
    randExp k (fun T => a * f T + b) = a * randExp k f + b := by
  have hC : ((Fintype.card ι).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  rw [randExp, randExp, sum_add_distrib, ← mul_sum, sum_const, card_powersetCard, card_univ,
    nsmul_eq_mul]
  field_simp

/-- **For a uniform $k$-subset of $\{1, \dots, N\}$ with $k \ge 1$ and $N \ge k$, twice the sample
mean minus one is unbiased for $N$, with variance $(N + 1)(N - k)/(3k)$.** Let $k \ge 1$ and
$N \ge k$ be natural numbers; the expectations are averages over the subsets $S$ of
$\{1, \dots, N\}$ with $k$ elements, and $\bar S$ is the mean of the elements of $S$. Then

1. $E[2\bar S - 1] = N$;
2. $E[(2\bar S - 1 - N)^2] = (N + 1)(N - k)/(3k)$.

Source: for $k < N$, the mean and the variance of a sample mean under sampling without replacement,
the case without control values of the theorem of J. Neyman, *On the application of probability
theory to agricultural experiments* (1923); translated by D. M. Dabrowska and T. P. Speed,
Statistical Science 5(4) (1990), 465–472, applied to the serials $1, \dots, N$; for $k = N$ the
sample is $\{1, \dots, N\}$. Derived here: the two formulas for the serials. -/
theorem mean_estimator {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    𝔼 S ∈ (Icc 1 N).powersetCard k, (2 * (∑ x ∈ S, (x : ℝ)) / k - 1) = N ∧
    𝔼 S ∈ (Icc 1 N).powersetCard k, (2 * (∑ x ∈ S, (x : ℝ)) / k - 1 - N) ^ 2 =
      ((N : ℝ) + 1) * (N - k) / (3 * k) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  obtain ⟨hs1, hs2⟩ := sums_serials N
  rcases eq_or_lt_of_le hkN with rfl | hlt
  · -- The sample is the whole population.
    have hP : (Icc 1 k).powersetCard k = {Icc 1 k} := by
      have h := powersetCard_self (Icc 1 k)
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at h
    rw [hP, expect_singleton, expect_singleton, hs1]
    constructor
    · field_simp
      ring
    · field_simp
      ring
  · -- The population of units `1, …, N` with values `y x = x`, and no control values.
    set y : Icc 1 N → ℝ := fun x => ((x : ℕ) : ℝ) with hy
    have hcard : Fintype.card (Icc 1 N) = N := by simp
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hN1 : (N : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
      linarith
    have hkN' : k ≤ Fintype.card (Icc 1 N) := by omega
    -- An average over the samples of a function of the sum of the serials is an expectation
    -- under complete randomization of the same function of `k` times the sample mean.
    have key : ∀ F : ℝ → ℝ, 𝔼 S ∈ (Icc 1 N).powersetCard k, F (∑ x ∈ S, (x : ℝ)) =
        randExp k (fun T => F (k * diffInMeans (fun _ => 0) y T)) := by
      intro F
      rw [expect_eq_sum_div_card, card_samples, randExp, hcard, sum_samples_eq]
      congr 1
      refine sum_congr rfl fun T hT => ?_
      rw [sum_map, diffInMeans, sampleMean, sampleMean, (mem_powersetCard.1 hT).2]
      simp only [Embedding.subtype_apply, sum_const_zero, zero_div, sub_zero, hy]
      congr 1
      field_simp
    have hate : ate (fun _ => 0) y = ((N : ℝ) + 1) / 2 := by
      rw [ate, popMean, hcard]
      simp only [sub_zero, hy]
      rw [sum_coe_sort (Icc 1 N) (fun x => (x : ℝ)), hs1]
      field_simp
    have hpop : popVar y = (N : ℝ) * (N + 1) / 12 := by
      have hm : popMean y = ((N : ℝ) + 1) / 2 := by
        rw [← hate, ate]
        simp only [sub_zero]
      rw [popVar, hm, hcard, sum_coe_sort (Icc 1 N) (fun x => ((x : ℝ) - ((N : ℝ) + 1) / 2) ^ 2)]
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [hs1, hs2]
      field_simp
      ring
    have hpop0 : popVar (fun _ : Icc 1 N => (0 : ℝ)) = 0 := by
      simp [popVar, popMean]
    constructor
    · rw [key (fun x => 2 * x / k - 1)]
      calc randExp k (fun T => 2 * (k * diffInMeans (fun _ => 0) y T) / k - 1)
          = randExp k (fun T => 2 * diffInMeans (fun _ => 0) y T + (-1)) := by
            congr 1
            funext T
            field_simp
            ring
        _ = N := by
            rw [randExp_affine hkN', randExp_diffInMeans _ _ hk (by omega), hate]
            ring
    · rw [key (fun x => (2 * x / k - 1 - N) ^ 2)]
      calc randExp k (fun T => (2 * (k * diffInMeans (fun _ => 0) y T) / k - 1 - N) ^ 2)
          = randExp k (fun T => 4 * (diffInMeans (fun _ => 0) y T - ate (fun _ => 0) y) ^ 2 +
              0) := by
            congr 1
            funext T
            rw [hate]
            field_simp
            ring
        _ = ((N : ℝ) + 1) * (N - k) / (3 * k) := by
            rw [randExp_affine hkN', randExp_sq_diffInMeans_sub_ate _ _ hk (by omega), hpop0,
              hcard]
            simp only [sub_zero]
            rw [hpop]
            field_simp
            ring

/-- **For $k \ge 1$, among functions of the largest element of a uniform $k$-subset of
$\{1, \dots, N\}$, only $(1 + 1/k)m - 1$ is unbiased for $N$ for every $N \ge k$, on the integers
$m \ge k$.** Let $k \ge 1$ be a natural number and $g$ a real function on the natural numbers such
that, for every $N \ge k$, the average of $g(M)$ over the subsets of $\{1, \dots, N\}$ with $k$
elements, $M$ being the largest element, is $N$. Then $g(m) = (1 + 1/k)m - 1$ for every integer
$m \ge k$.

Source: L. A. Goodman, *Serial number analysis*, Journal of the American Statistical Association 47
(1952); the proof is derived here. -/
theorem largest_estimator_unique {k : ℕ} (hk : 1 ≤ k) (g : ℕ → ℝ)
    (hg : ∀ N, k ≤ N → 𝔼 S ∈ (Icc 1 N).powersetCard k, g (S.sup id) = N) :
    ∀ m, k ≤ m → g m = (1 + 1 / (k : ℝ)) * m - 1 := by
  have hzero : ∀ N, k ≤ N → ∑ m ∈ Icc 1 N,
      (g m - ((1 + 1 / (k : ℝ)) * m - 1)) * ((m - 1).choose (k - 1) : ℝ) = 0 := by
    intro N hN
    have hC : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hN
    have hgN := hg N hN
    have hhN := (largest_estimator hk hN).2.1
    rw [expect_eq_sum_div_card, card_samples, div_eq_iff hC.ne'] at hgN hhN
    rw [← sum_largest (N := N) hk (fun m => g m - ((1 + 1 / (k : ℝ)) * m - 1)),
      sum_sub_distrib, hgN, hhN, sub_self]
  intro m hm
  have hpos : (0 : ℝ) < ((m - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hm1 := hzero m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [sum_Icc_succ_top (by omega)] at hm1
  have hprev : ∑ x ∈ Icc 1 n,
      (g x - ((1 + 1 / (k : ℝ)) * x - 1)) * ((x - 1).choose (k - 1) : ℝ) = 0 := by
    rcases le_or_gt k n with hkn | hkn
    · exact hzero n hkn
    · refine sum_eq_zero fun x hx => ?_
      have hx' := mem_Icc.1 hx
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  rw [hprev, zero_add] at hm1
  have := (mul_eq_zero.1 hm1).resolve_right hpos.ne'
  linarith

end MathlibExt.Probability.Statistics.SerialNumberEstimation
