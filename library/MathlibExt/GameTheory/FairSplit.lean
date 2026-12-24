/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# The exact smaller side of an independent fair split

Choose a subset of the marked bidders uniformly. Each of its members supplies one of the counts,
and everyone outside supplies the other. The smaller count is a lower-bound statistic in the
revenue analysis, not in general the realized revenue on a bid profile.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators

namespace MathlibExt.GameTheory.FairSplit

/-- **Expected number of marked bidders on the smaller side.** For $k$ distinct marked bidders,
each independently and fairly assigned left or right, take the mean of the smaller of the two
counts. The expectation is uniform over all subsets of the $k$ bidders, including the two
partitions that leave a side empty when $k>0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.6.3 and Claim 15.6.10, pp. 282–283, use the smaller
winner count in the two random samples. The finite-subset representation is used here. -/
def smaller (k : ℕ) : ℝ := 𝔼 S : Finset (Fin k), (min S.card (k - S.card) : ℕ)

private theorem count_sum (k : ℕ) : smaller k =
    (∑ i ∈ range (k + 1), (k.choose i : ℝ) * (min i (k - i) : ℕ)) / 2 ^ k := by
  rw [smaller, expect_eq_sum_div_card]
  rw [← powerset_univ, sum_powerset_apply_card (fun i : ℕ => ((min i (k - i) : ℕ) : ℝ))]
  simp

-- Summing the signed imbalance up to a cut telescopes to one binomial coefficient.
private theorem partialImbalance (n j : ℕ) (hj : j ≤ n + 1) :
    ∑ i ∈ range (j + 1), (n + 1).choose i * ((n + 1 : ℝ) - 2 * i) =
      (n + 1 : ℝ) * n.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ih (by omega)]
    have p := Nat.choose_mul_succ_eq n (j + 1)
    have h₁ : (n.choose (j + 1) : ℝ) * (n + 1) =
        ((n + 1).choose (j + 1) : ℝ) * ((n + 1 : ℝ) - (j + 1)) := by
      have eq := congrArg (fun t : ℕ => (t : ℝ)) p
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub (by omega : j + 1 ≤ n + 1)] using eq
    have h₂ : (n + 1 : ℝ) * n.choose j = (n + 1).choose (j + 1) * (j + 1 : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n j
    push_cast; nlinarith only [h₁, h₂]

private theorem excess (k : ℕ) (hk : 0 < k) :
    ∑ i ∈ range (k + 1), (k.choose i : ℝ) * max ((k : ℝ) - 2 * i) 0 =
      (k : ℝ) * (k - 1).choose (k / 2) := by
  let cut := k / 2 + 1
  let f := fun i => (k.choose i : ℝ) * max ((k : ℝ) - 2 * i) 0
  change ∑ i ∈ range (k + 1), f i = _
  rw [← sum_range_add_sum_Ico f (show cut ≤ k + 1 by dsimp [cut]; omega)]
  have tail : ∑ i ∈ Ico cut (k + 1), f i = 0 := by
    apply sum_eq_zero; intro i hi
    have lo := (mem_Ico.mp hi).1; dsimp [cut] at lo
    have h : (k : ℝ) ≤ 2 * i := by exact_mod_cast (by omega : k ≤ 2 * i)
    simp [f, max_eq_right (sub_nonpos.mpr h)]
  rw [tail, add_zero]
  calc
    _ = ∑ i ∈ range cut, (k.choose i : ℝ) * ((k : ℝ) - 2 * i) := by
      apply sum_congr rfl; intro i hi; have hh := mem_range.mp hi; dsimp [cut] at hh
      have z : (2 : ℝ) * i ≤ k := by exact_mod_cast (by omega : 2 * i ≤ k)
      simp [f, max_eq_left (sub_nonneg.mpr z)]
    _ = _ := by cases k with
                | zero => omega
                | succ n => simpa [cut] using partialImbalance n ((n + 1) / 2) (by omega)

/-- **Exact expected smaller count in a fair split.** Let $k\ge1$ marked bidders choose sides
independently with probability one half. The expected size of the smaller group equals
$k(1/2-2^{-k}{k-1\choose\lfloor k/2\rfloor})$. This computes the count statistic, rather
than asserting that the actual auction always extracts that amount of revenue.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.9, p. 286, asks for this finite binomial identity
in the random-sampling revenue-extraction analysis. The proof and the single-bidder case are
verified here. -/
theorem exact_smaller (k : ℕ) (hk : 0 < k) :
    smaller k = k * (1 / 2 - ((k - 1).choose (k / 2) : ℝ) / 2 ^ k) := by
  rw [count_sum]
  have term (i : ℕ) (hi : i ∈ range (k + 1)) :
      (k.choose i : ℝ) * (min i (k - i) : ℕ) =
        (k.choose i : ℝ) * k - i * k.choose i - (k.choose i : ℝ) * max ((k : ℝ) - 2 * i) 0 := by
    have h := mem_range.mp hi; have ik : i ≤ k := by omega
    by_cases left : i ≤ k - i
    · have z : (2 : ℝ) * i ≤ k := by exact_mod_cast (by omega : 2 * i ≤ k)
      rw [min_eq_left left, max_eq_left (sub_nonneg.mpr z)]; ring
    · have z : (k : ℝ) ≤ 2 * i := by exact_mod_cast (by omega : k ≤ 2 * i)
      rw [min_eq_right (by omega), Nat.cast_sub ik, max_eq_right (sub_nonpos.mpr z)]; ring
  rw [sum_congr rfl term, sum_sub_distrib, sum_sub_distrib, ← sum_mul, excess k hk]
  have s : ∑ i ∈ range (k + 1), (k.choose i : ℝ) = 2 ^ k := by exact_mod_cast Nat.sum_range_choose k
  have m : ∑ i ∈ range (k + 1), (i : ℝ) * k.choose i = k * (2 : ℝ) ^ (k - 1) := by
    exact_mod_cast Nat.sum_range_mul_choose k
  rw [s, m]; have pw : (2 : ℝ)^k = 2 * 2^(k - 1) := by
    calc
      _ = (2 : ℝ)^((k - 1) + 1) := congrArg _ (by omega)
      _ = _ := by rw [pow_succ]; ring
  rw [pw]; field_simp; ring

private def ratio (m : ℕ) : ℝ := 1 / 2 - (m.centralBinom : ℝ) / (2 * 4 ^ m)

private theorem even_peak (m : ℕ) (hm : 0 < m) :
    2 * (2 * m - 1).choose m = m.centralBinom := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.centralBinom_eq_two_mul_choose]
  have a : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
  rw [a, Nat.add_sub_cancel, Nat.choose_succ_succ (2 * j + 1) j]
  have b := Nat.choose_symm (n := 2 * j + 1) (k := j + 1) (by omega)
  rw [show 2 * j + 1 - (j + 1) = j by omega] at b
  change 2 * (2 * j + 1).choose (j + 1) = (2 * j + 1).choose j + (2 * j + 1).choose (j + 1)
  rw [b]; omega

/-- **Even and odd sample sizes have the same normalized split guarantee in pairs.** For
$m\ge1$ the expected smaller fraction of $2m$ fair independent choices equals that for
$2m+1$. This common fraction is strictly less than the corresponding fraction for $2m+2$.
Thus the fraction improves in steps, not strictly at every added bidder.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.9, p. 286, requests the exact smaller-count
formula. The parity pairing and strict comparison of successive pairs are proved here. -/
theorem paired_fractions (m : ℕ) (hm : 0 < m) :
    smaller (2 * m) / (2 * (m : ℝ)) = smaller (2 * m + 1) / (2 * (m : ℝ) + 1) ∧
    smaller (2 * m) / (2 * (m : ℝ)) < smaller (2 * (m + 1)) / (2 * ((m : ℝ) + 1)) := by
  have pair (j : ℕ) (hj : 0 < j) :
      smaller (2 * j) / (2 * (j : ℝ)) = ratio j ∧
      smaller (2 * j + 1) / (2 * (j : ℝ) + 1) = ratio j := by
    have z : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    have e : 2 * (((2 * j - 1).choose j : ℕ) : ℝ) = j.centralBinom := by
      exact_mod_cast even_peak j hj
    have pow2 : (2 : ℝ) ^ (2 * j) = 4^j := by rw [pow_mul]; norm_num
    constructor
    · rw [exact_smaller _ (by omega)]; simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      push_cast; rw [pow2, ratio]; field_simp; linarith
    · rw [exact_smaller _ (by omega)]
      simp only [Nat.add_sub_cancel, Nat.mul_add_div (by decide : 0 < 2),
        Nat.div_eq_of_lt (by decide : 1 < 2), Nat.add_zero, pow_succ, pow2]
      rw [← Nat.centralBinom_eq_two_mul_choose]; push_cast; rw [ratio]; field_simp
  obtain ⟨ev, od⟩ := pair m hm
  refine ⟨ev.trans od.symm, ev.trans_lt (?_ : ratio m < _)⟩
  have hnxt := (pair (m + 1) (by omega)).1
  push_cast at hnxt
  rw [hnxt, ratio, ratio]
  have hrec : ((m : ℝ) + 1) * ((m + 1).centralBinom : ℕ) =
      2 * (2 * (m : ℝ) + 1) * m.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  have hpos : 0 < (m.centralBinom : ℝ) := by exact_mod_cast m.centralBinom_pos
  have step : ((m + 1).centralBinom : ℝ) < 4 * m.centralBinom := by
    apply lt_of_mul_lt_mul_left (a := (m : ℝ) + 1) _ (by positivity)
    nlinarith only [hrec, hpos]
  rw [pow_succ]; apply sub_lt_sub_left
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_lt_mul_of_pos_right step (by positivity : 0 < 2 * (4 : ℝ)^m)]

/-- **Lower estimate from two sample-target guarantees.** Suppose there are $k≥2$ marked
bidders and a common nonnegative price $p$. On every partition, the left and right targets cover
at least the price times their respective marked counts. If receipts cover the smaller target,
then, averaging uniformly over all partitions, expected receipts are at least $p$ times
`smaller k`, the expected size of the smaller side, and $p$ times `smaller k` is at least
$pk/4$. The closed form of `smaller k` is `exact_smaller`. This is a count certificate; actual
receipts can exceed the minimum.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 15.6.9 and Claim 15.6.10, pp. 282–283, use the two
sample target bounds and obtain one quarter of the benchmark. Exercise 15.9, p. 286, asks for
the exact count factor. The resulting bound for arbitrary target and receipt functions, not an
identity for auction revenue, is verified here. -/
theorem sample_target_bound (k : ℕ) (hk : 2 ≤ k) (p : ℝ) (hp : 0 ≤ p)
    (L R revenue : Finset (Fin k) → ℝ)
    (left : ∀ S, p * S.card ≤ L S) (right : ∀ S, p * (k - S.card : ℕ) ≤ R S)
    (cover : ∀ S, min (L S) (R S) ≤ revenue S) :
    p * (k / 4 : ℝ) ≤ p * smaller k ∧ p * smaller k ≤ 𝔼 S, revenue S := by
  have even (m : ℕ) (hm : 0 < m) : (1 / 4 : ℝ) ≤ smaller (2 * m) / (2 * (m : ℝ)) := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases z : m = 0
      · subst m; norm_num [exact_smaller 2 (by decide)]
      · have e := (paired_fractions m (by omega)).2
        push_cast at e ⊢; exact (ih (by omega)).trans e.le
  have quarter : (k : ℝ) / 4 ≤ smaller k := by
    let m := k / 2
    have hm : 0 < m := by dsimp [m]; omega
    have a := even m hm
    rcases (show k = 2 * m ∨ k = 2 * m + 1 by dsimp [m]; omega) with e | e
    · rw [e]; push_cast; linarith [(le_div_iff₀ (by positivity)).mp a]
    · rw [(paired_fractions m hm).1] at a
      rw [e]; push_cast; linarith [(le_div_iff₀ (by positivity)).mp a]
  refine ⟨mul_le_mul_of_nonneg_left quarter hp, ?_⟩
  unfold smaller; rw [mul_expect]; apply expect_le_expect; intro S _
  apply le_trans _ (cover S); apply le_min
  · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_left S.card (k - S.card)) hp).trans
      (left S)
  · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right S.card (k - S.card)) hp).trans
      (right S)

end MathlibExt.GameTheory.FairSplit
