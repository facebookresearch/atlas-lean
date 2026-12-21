/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 939, finiteness question
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import MathlibExt.NumberTheory.KFull
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem939Question2Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`EP-939`), CC BY 4.0. -/

/-- A finite set of naturals is collectively coprime when its gcd is one. -/
@[reducible] def IsCoprime (S : Finset ℕ) : Prop :=
  S.gcd id = 1

/-- Sets of `r - 2` distinct positive, collectively coprime, `r`-powerful numbers whose sum is
itself `r`-powerful (the same set as `ErdosProblem939.Erdos939Sums`). -/
def Erdos939Sums (r : ℕ) :=
  {S : Finset ℕ | S.card = r - 2 ∧ IsCoprime S ∧ Nat.IsKFull r (∑ s ∈ S, s) ∧
    ∀ s ∈ S, 0 < s ∧ Nat.IsKFull r s}

/-- Are there at most finitely many solutions for each fixed `r ≥ 4`? -/
def conjecture : Prop :=
  ∀ r : ℕ, 4 ≤ r →
    (Erdos939Sums r).Finite

/-- The set of the four numbers `(u - v) ^ 6`, `12 * u ^ 5 * v`, `40 * u ^ 3 * v ^ 3` and
`12 * u * v ^ 5`, where `-` is truncated subtraction on `ℕ`. For `v ≤ u` the four terms, counted
with multiplicity, add up to `(u + v) ^ 6`, because `(u + v) ^ 6 - (u - v) ^ 6` is twice the sum
of the odd-index terms `6 u ^ 5 v`, `20 u ^ 3 v ^ 3` and `6 u v ^ 5` of the binomial expansion.
When the four numbers are distinct, the `Finset` has the same sum.
When a positive term is repeated, the sum is smaller: at `u = v = 1` two of them are `12`, so the
`Finset` has three elements and sums to `52`, not `64`.
For `0 < v` and `1000 * v ≤ u`, as in the family used below, the four numbers are distinct, so the
set has four elements. -/
def summands (u v : ℕ) : Finset ℕ :=
  {(u - v) ^ 6, 12 * u ^ 5 * v, 40 * u ^ 3 * v ^ 3, 12 * u * v ^ 5}

private theorem isKFull_pow_self {k m : ℕ} (hm : m ≠ 0) : Nat.IsKFull k (m ^ k) := by
  refine ⟨pow_ne_zero _ hm, fun p hp hpd => ?_⟩
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpd) k

/-- A number divisible by `30 ^ 6` and by `q ^ 6` whose prime factors all divide `30` or `q` is
`6`-full. -/
private theorem isKFull_six_of {q n : ℕ} (hn : n ≠ 0) (h30 : 30 ^ 6 ∣ n) (hq : q ^ 6 ∣ n)
    (hrad : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ 30 ∨ p ∣ q) : Nat.IsKFull 6 n := by
  refine ⟨hn, fun p hp hpn => ?_⟩
  rcases hrad p hp hpn with h | h
  · exact (pow_dvd_pow_of_dvd h 6).trans h30
  · exact (pow_dvd_pow_of_dvd h 6).trans hq

private theorem prime_dvd_of_dvd_mul {q c i j p : ℕ} (hc : c ∣ 30 ^ 3) (hp : p.Prime)
    (h : p ∣ c * q ^ i * 30 ^ j) : p ∣ 30 ∨ p ∣ q := by
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact Or.inl (hp.dvd_of_dvd_pow (h.trans hc))
    · exact Or.inr (hp.dvd_of_dvd_pow h)
  · exact Or.inl (hp.dvd_of_dvd_pow h)

private theorem summands_lt {u v : ℕ} (hv : 0 < v) (hu : 1000 * v ≤ u) :
    12 * u * v ^ 5 < 40 * u ^ 3 * v ^ 3 ∧ 40 * u ^ 3 * v ^ 3 < 12 * u ^ 5 * v ∧
      12 * u ^ 5 * v < (u - v) ^ 6 := by
  have hu0 : 0 < u := by omega
  have hsq : (1000 * v) ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hu 2
  refine ⟨?_, ?_, ?_⟩
  · have h : 12 * v ^ 2 < 40 * u ^ 2 := by nlinarith
    have hp : 0 < u * v ^ 3 := by positivity
    calc 12 * u * v ^ 5 = (u * v ^ 3) * (12 * v ^ 2) := by ring
      _ < (u * v ^ 3) * (40 * u ^ 2) := mul_lt_mul_of_pos_left h hp
      _ = 40 * u ^ 3 * v ^ 3 := by ring
  · have h : 40 * v ^ 2 < 12 * u ^ 2 := by nlinarith
    have hp : 0 < u ^ 3 * v := by positivity
    calc 40 * u ^ 3 * v ^ 3 = (u ^ 3 * v) * (40 * v ^ 2) := by ring
      _ < (u ^ 3 * v) * (12 * u ^ 2) := mul_lt_mul_of_pos_left h hp
      _ = 12 * u ^ 5 * v := by ring
  · obtain ⟨w, rfl⟩ : ∃ w, u = w + v := ⟨u - v, by omega⟩
    rw [Nat.add_sub_cancel]
    have hw : 999 * v ≤ w := by omega
    have hwp : 0 < w := by omega
    have h1 : (w + v) ^ 5 ≤ (2 * w) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    calc 12 * (w + v) ^ 5 * v ≤ 12 * (2 * w) ^ 5 * v := by gcongr
      _ = (384 * v) * w ^ 5 := by ring
      _ < w * w ^ 5 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = w ^ 6 := by ring

private theorem card_four {a b c d : ℕ} (h1 : d < c) (h2 : c < b) (h3 : b < a) :
    ({a, b, c, d} : Finset ℕ).card = 4 ∧ ∑ s ∈ ({a, b, c, d} : Finset ℕ), s = a + b + c + d := by
  have n1 : a ∉ ({b, c, d} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have n2 : b ∉ ({c, d} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have n3 : c ∉ ({d} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2,
    Finset.card_insert_of_notMem n3, Finset.card_singleton,
    Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_insert n3, Finset.sum_singleton]
  omega

private theorem sum_summands {u v : ℕ} (hv : 0 < v) (hu : 1000 * v ≤ u) :
    (summands u v).card = 4 ∧ ∑ s ∈ summands u v, s = (u + v) ^ 6 := by
  obtain ⟨h1, h2, h3⟩ := summands_lt hv hu
  obtain ⟨hc, hs⟩ := card_four h1 h2 h3
  refine ⟨hc, ?_⟩
  unfold summands
  rw [hs]
  obtain ⟨w, rfl⟩ : ∃ w, u = w + v := ⟨u - v, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

private theorem pow_lt_of_hundred_le {q : ℕ} (hq : 100 ≤ q) : 30 ^ 6 < q ^ 6 :=
  Nat.pow_lt_pow_left (by omega) (by norm_num)

private theorem isKFull_second {q : ℕ} (hq : 100 ≤ q) :
    0 < 12 * (q ^ 6) ^ 5 * 30 ^ 6 ∧ Nat.IsKFull 6 (12 * (q ^ 6) ^ 5 * 30 ^ 6) := by
  have e : 12 * (q ^ 6) ^ 5 * 30 ^ 6 = 12 * q ^ 30 * 30 ^ 6 := by ring
  rw [e]
  have hq0 : 0 < q := by omega
  refine ⟨by positivity, isKFull_six_of (by positivity) ⟨12 * q ^ 30, by ring⟩
    ⟨12 * q ^ 24 * 30 ^ 6, by ring⟩ fun p hp h => prime_dvd_of_dvd_mul ?_ hp h⟩
  norm_num

private theorem isKFull_third {q : ℕ} (hq : 100 ≤ q) :
    0 < 40 * (q ^ 6) ^ 3 * (30 ^ 6) ^ 3 ∧ Nat.IsKFull 6 (40 * (q ^ 6) ^ 3 * (30 ^ 6) ^ 3) := by
  have e : 40 * (q ^ 6) ^ 3 * (30 ^ 6) ^ 3 = 40 * q ^ 18 * 30 ^ 18 := by ring
  rw [e]
  have hq0 : 0 < q := by omega
  refine ⟨by positivity, isKFull_six_of (by positivity) ⟨40 * q ^ 18 * 30 ^ 12, by ring⟩
    ⟨40 * q ^ 12 * 30 ^ 18, by ring⟩ fun p hp h => prime_dvd_of_dvd_mul ?_ hp h⟩
  norm_num

private theorem isKFull_fourth {q : ℕ} (hq : 100 ≤ q) :
    0 < 12 * q ^ 6 * (30 ^ 6) ^ 5 ∧ Nat.IsKFull 6 (12 * q ^ 6 * (30 ^ 6) ^ 5) := by
  have e : 12 * q ^ 6 * (30 ^ 6) ^ 5 = 12 * q ^ 6 * 30 ^ 30 := by ring
  rw [e]
  have hq0 : 0 < q := by omega
  refine ⟨by positivity, isKFull_six_of (by positivity) ⟨12 * q ^ 6 * 30 ^ 24, by ring⟩
    ⟨12 * 30 ^ 30, by ring⟩ fun p hp h => prime_dvd_of_dvd_mul ?_ hp h⟩
  norm_num

/-- Each summand is positive and `6`-powerful. The first, `(q ^ 6 - 30 ^ 6) ^ 6`, is a nonzero
sixth power. The other three are divisible by `30 ^ 6` and `q ^ 6`, and their prime factors are
those of `30 * q`. -/
private theorem isKFull_summands {q : ℕ} (hq : 100 ≤ q) :
    ∀ s ∈ summands (q ^ 6) (30 ^ 6), 0 < s ∧ Nat.IsKFull 6 s := by
  intro s hs
  simp only [summands, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with h | h | h | h
  · have hne : q ^ 6 - 30 ^ 6 ≠ 0 := by have := pow_lt_of_hundred_le hq; omega
    rw [h]
    exact ⟨pow_pos (Nat.pos_of_ne_zero hne) 6, isKFull_pow_self hne⟩
  · rw [h]; exact isKFull_second hq
  · rw [h]; exact isKFull_third hq
  · rw [h]; exact isKFull_fourth hq

private theorem coprime_diff {q : ℕ} (hq : Nat.Coprime q 30) (hlt : 30 ^ 6 < q ^ 6) :
    Nat.Coprime (q ^ 6 - 30 ^ 6) 30 ∧ Nat.Coprime (q ^ 6 - 30 ^ 6) q := by
  have hsplit : q ^ 6 = (q ^ 6 - 30 ^ 6) + 30 ^ 6 := by omega
  constructor
  · refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
    have h3 : p ∣ q ^ 6 := by
      rw [hsplit]
      exact dvd_add h1 (dvd_pow h2 (by norm_num))
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hq (hp.dvd_of_dvd_pow h3) h2)
  · refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
    have h3 : p ∣ 30 ^ 6 := by
      have h4 : p ∣ q ^ 6 := dvd_pow h2 (by norm_num)
      rw [hsplit] at h4
      exact (Nat.dvd_add_right h1).1 h4
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hq h2 (hp.dvd_of_dvd_pow h3))

private theorem gcd_eq_one_of_coprime_mem {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (h : Nat.Coprime a b) : S.gcd id = 1 :=
  Nat.eq_one_of_dvd_coprimes h (Finset.gcd_dvd (f := id) ha) (Finset.gcd_dvd (f := id) hb)

private theorem gcd_summands {q : ℕ} (hq : 100 ≤ q) (hcop : Nat.Coprime q 30) :
    IsCoprime (summands (q ^ 6) (30 ^ 6)) := by
  have hlt : 30 ^ 6 < q ^ 6 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  obtain ⟨hm30, hmq⟩ := coprime_diff hcop hlt
  have h12 : Nat.Coprime (q ^ 6 - 30 ^ 6) 12 :=
    Nat.Coprime.coprime_dvd_right (by norm_num : 12 ∣ 30 ^ 3) (hm30.pow_right 3)
  have h30 : Nat.Coprime (q ^ 6 - 30 ^ 6) ((30 ^ 6) ^ 5) := by
    rw [← pow_mul]
    exact hm30.pow_right _
  have hc : Nat.Coprime ((q ^ 6 - 30 ^ 6) ^ 6) (12 * q ^ 6 * (30 ^ 6) ^ 5) :=
    Nat.Coprime.pow_left 6
      (Nat.Coprime.mul_right (Nat.Coprime.mul_right h12 (hmq.pow_right 6)) h30)
  refine gcd_eq_one_of_coprime_mem (a := (q ^ 6 - 30 ^ 6) ^ 6)
    (b := 12 * q ^ 6 * (30 ^ 6) ^ 5) ?_ ?_ hc
  · unfold summands
    exact Finset.mem_insert_self _ _
  · unfold summands
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)))

/-- For `q ≥ 100` coprime to `30`, `summands (q ^ 6) (30 ^ 6)` lies in `Erdos939Sums 6`: it has
`4 = 6 - 2` positive `6`-full elements with gcd `1`, and their sum `(q ^ 6 + 30 ^ 6) ^ 6` is
`6`-full. The bound `q ≥ 100` makes the four elements pairwise distinct (`1000 * 30 ^ 6 ≤ q ^ 6`),
and `Nat.Coprime q 30` makes their gcd `1`: a common prime factor of `q` and `30` would divide all
four. -/
theorem summands_mem_erdos939Sums {q : ℕ} (hq : 100 ≤ q) (hcop : Nat.Coprime q 30) :
    summands (q ^ 6) (30 ^ 6) ∈ Erdos939Sums 6 := by
  have hu : 1000 * 30 ^ 6 ≤ q ^ 6 :=
    calc 1000 * 30 ^ 6 ≤ 100 ^ 6 := by norm_num
      _ ≤ q ^ 6 := Nat.pow_le_pow_left hq 6
  obtain ⟨hc, hs⟩ := sum_summands (by norm_num : 0 < 30 ^ 6) hu
  refine ⟨hc, gcd_summands hq hcop, ?_, isKFull_summands hq⟩
  rw [hs]
  exact isKFull_pow_self (by positivity)

/-- There are infinitely many sets of `4 = 6 - 2` distinct positive, collectively coprime,
`6`-full numbers whose sum is `6`-full: `Erdos939Sums 6` is infinite. The sets
`summands ((30 * (k + 4) + 1) ^ 6) (30 ^ 6)` for `k : ℕ` are pairwise different, since their sums
`((30 * (k + 4) + 1) ^ 6 + 30 ^ 6) ^ 6` are. -/
theorem erdos939Sums_six_infinite : (Erdos939Sums 6).Infinite := by
  have hcop : ∀ k : ℕ, Nat.Coprime (30 * (k + 4) + 1) 30 := fun k => by
    simp [Nat.coprime_comm]
  have hmem : ∀ k : ℕ, summands ((30 * (k + 4) + 1) ^ 6) (30 ^ 6) ∈ Erdos939Sums 6 :=
    fun k => summands_mem_erdos939Sums (by omega) (hcop k)
  have hinj : Function.Injective fun k : ℕ => summands ((30 * (k + 4) + 1) ^ 6) (30 ^ 6) := by
    intro k k' hk
    have hsum : ∀ j : ℕ, ∑ s ∈ summands ((30 * (j + 4) + 1) ^ 6) (30 ^ 6), s =
        ((30 * (j + 4) + 1) ^ 6 + 30 ^ 6) ^ 6 := fun j =>
      (sum_summands (by norm_num : 0 < 30 ^ 6)
        (calc 1000 * 30 ^ 6 ≤ 100 ^ 6 := by norm_num
          _ ≤ (30 * (j + 4) + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6)).2
    have h1 := hsum k
    have h2 := hsum k'
    simp only at hk
    rw [hk, h2] at h1
    have h3 := Nat.pow_left_injective (by norm_num : 6 ≠ 0) h1.symm
    have h4 := Nat.pow_left_injective (by norm_num : 6 ≠ 0) (Nat.add_right_cancel h3)
    omega
  exact Set.infinite_of_injective_forall_mem hinj hmem

-- Carried source audit `UM-00002394-Q002` (see the Moved/ record).

/--
Resolved false: `conjecture` fails, because `Erdos939Sums 6` is infinite
(`erdos939Sums_six_infinite`). The sources record infinitely many solutions for every `r ≥ 6`; this
module proves the case `r = 6`, which already refutes the claim that the set is finite for every
`r ≥ 4`. The cases
`r = 4` and `r = 5` are not decided here. The family is the expansion
`(X + Y) ^ 6 = (X - Y) ^ 6 + 12 X ^ 5 Y + 40 X ^ 3 Y ^ 3 + 12 X Y ^ 5` at `X = q ^ 6` and
`Y = 30 ^ 6`, as in the construction cited below. There `q` is a prime above `30`; here `q` is any
number `≥ 100` coprime to `30` (the proof uses `q = 30 k + 1`), since only coprimality to `30` is
used. Source: Liam Price, comment recording an infinite construction for every r ≥ 6,
https://www.erdosproblems.com/forum/thread/939#post-6640; T. F. Bloom, Erdős Problem #939,
erdosproblems.com, https://www.erdosproblems.com/939. Moved from
`OpenConjectures/NumberTheory/ErdosProblem939Question2`.
-/
theorem conjecture_refuted : ¬ conjecture :=
  fun h => erdos939Sums_six_infinite (h 6 (by norm_num))

end MathlibExt.NumberTheory.ErdosProblem939Question2Wanted
