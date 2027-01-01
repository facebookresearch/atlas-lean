/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic

/-!
# Where to look for an amount on which greedy change-making fails

Greedy change-making pays an amount with as many coins of the largest value as fit, then the rest
with the smaller coins. For some coin systems it does not use the fewest coins: with the coins
$1, 3, 4$ it pays $6$ as $4 + 1 + 1$ instead of $3 + 3$. For $m \ge 3$ coins
$1 = c_1 < \dots < c_m$, the smallest amount on which greedy is not optimal, if there is one, lies
strictly between $c_3 + 1$ and $c_{m-1} + c_m$. So checking the amounts of that window decides
whether greedy is optimal on every amount. In Lean the coins are numbered from $0$:
$c_0 = 1 < c_1 < \dots < c_{m-1}$, and the window is $c_2 + 1 < x < c_{m-2} + c_{m-1}$.

* `greedy`, `IsCounterexample`: the number of coins of greedy, and an amount on which it is not
  optimal.
* `lt_and_lt_of_isCounterexample`: the smallest such amount lies in the window.
* `forall_not_isCounterexample_iff`: greedy is optimal on every amount exactly when it is optimal
  in the window.

**Reading.** For the coins $1, 3, 4$ the window is $5 < x < 7$, so $6$ is the smallest amount on
which greedy is not optimal (tests).

## References

* D. Kozen and S. Zaks, *Optimal bounds for the change-making problem*, Theoretical Computer
  Science 123 (1994), 377–388.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CanonicalCoinSystems

open Finset

/-- **The number of coins that greedy change-making uses.** For values $c_0, c_1, \dots$ of coins, a
natural number $k$ and an amount $x$, the number of coins that greedy uses with the coins
$c_0, \dots, c_{k-1}$: as many coins $c_{k-1}$ as fit, $\lfloor x / c_{k-1} \rfloor$, then greedy on
the rest $x \bmod c_{k-1}$ with the smaller coins. Taking the largest coin at most the amount left
again and again gives the same number of coins. For a coin of value $0$ the division of Lean gives
$0$; in the theorems every coin is positive.

Source: in substance, the greedy algorithm of D. Kozen and S. Zaks, *Optimal bounds for the
change-making problem*, Theoretical Computer Science 123 (1994), 377–388. -/
def greedy (c : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => x / c k + greedy c k (x % c k)

/-- **An amount on which greedy is not optimal.** For values $c_0, \dots, c_{m-1}$ of coins and an
amount $x$, some way of paying $x$, with $a_i$ coins of value $c_i$, uses fewer coins than greedy:
$\sum_i a_i c_i = x$ and $\sum_i a_i$ is less than the number of coins of greedy.

Source: in substance, the counterexamples of D. Kozen and S. Zaks, *Optimal bounds for the
change-making problem*, Theoretical Computer Science 123 (1994), 377–388. -/
def IsCounterexample (c : ℕ → ℕ) (m x : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∑ i ∈ range m, a i * c i = x ∧ ∑ i ∈ range m, a i < greedy c m x

-- Greedy pays nothing for the amount `0`.
private theorem greedy_zero (c : ℕ → ℕ) (k : ℕ) : greedy c k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [greedy, ih]

-- Coins above the amount do not change the greedy count.
private theorem greedy_of_lt (c : ℕ → ℕ) {j k x : ℕ} (hjk : j ≤ k)
    (h : ∀ i, j ≤ i → i < k → x < c i) : greedy c k x = greedy c j x := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    have hx := h k hjk (Nat.lt_succ_self k)
    rw [greedy, Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx, zero_add]
    exact ih fun i hi hik => h i hi (Nat.lt_succ_of_lt hik)

-- Greedy uses one coin on an amount that is a coin.
private theorem greedy_coin {c : ℕ → ℕ} {m i : ℕ} (hc : StrictMonoOn c (Set.Iio m))
    (hi : i < m) (hpos : 0 < c i) : greedy c m (c i) = 1 := by
  rw [greedy_of_lt c (j := i + 1) hi fun k hk hkm => hc (by simp; omega) (by simp; omega)
    (by omega)]
  rw [greedy, Nat.div_self hpos, Nat.mod_self, greedy_zero]

-- For an amount at least the largest coin, greedy takes the largest coin first.
private theorem greedy_sub_top {c : ℕ → ℕ} {m x : ℕ} (hm : 1 ≤ m) (hpos : 0 < c (m - 1))
    (hx : c (m - 1) ≤ x) : greedy c m x = greedy c m (x - c (m - 1)) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hpos hx ⊢
  rw [greedy, greedy]
  obtain ⟨y, rfl⟩ : ∃ y, x = y + c k := ⟨x - c k, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_div_right _ hpos, Nat.add_mod_right]
  ring

-- Greedy pays with coins: some way of paying `x` uses exactly the greedy number of coins.
private theorem exists_greedy {c : ℕ → ℕ} (h0 : c 0 = 1) :
    ∀ k, 1 ≤ k → ∀ x, ∃ a : ℕ → ℕ, (∑ i ∈ range k, a i * c i = x) ∧
      ∑ i ∈ range k, a i = greedy c k x := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro x
    refine ⟨fun _ => x, ?_, ?_⟩ <;> simp [greedy, h0]
  | succ k hk ih =>
    intro x
    obtain ⟨a, ha, hn⟩ := ih (x % c k)
    refine ⟨Function.update a k (x / c k), ?_, ?_⟩
    · rw [sum_range_succ, Function.update_self]
      rw [sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (by simp at hi; omega)]]
      rw [ha]
      exact Nat.mod_add_div' x (c k) |>.symm ▸ by ring
    · rw [sum_range_succ, Function.update_self, greedy]
      rw [sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (by simp at hi; omega)]]
      rw [hn]; ring

-- Removing one coin of index `j` from a way of paying removes `f j` from a weighted sum.
private theorem sum_update_sub (a f : ℕ → ℕ) {m j : ℕ} (hj : j < m) (ha : 1 ≤ a j) :
    ∑ i ∈ range m, Function.update a j (a j - 1) i * f i + f j = ∑ i ∈ range m, a i * f i := by
  rw [← add_sum_erase _ _ (mem_range.2 hj), ← add_sum_erase _ _ (mem_range.2 hj),
    Function.update_self, sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (ne_of_mem_erase hi)]]
  have : (a j - 1) * f j + f j = a j * f j := by
    obtain ⟨b, hb⟩ : ∃ b, a j = b + 1 := ⟨a j - 1, by omega⟩
    rw [hb, Nat.add_sub_cancel]; ring
  omega

-- Adding one coin of index `j` to a way of paying adds `f j` to a weighted sum.
private theorem sum_update_add (a f : ℕ → ℕ) {m j : ℕ} (hj : j < m) :
    ∑ i ∈ range m, Function.update a j (a j + 1) i * f i = ∑ i ∈ range m, a i * f i + f j := by
  rw [← add_sum_erase _ _ (mem_range.2 hj), ← add_sum_erase _ _ (mem_range.2 hj),
    Function.update_self, sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (ne_of_mem_erase hi)]]
  ring

-- A way of paying a positive amount uses some coin.
private theorem exists_pos_of_sum {c a : ℕ → ℕ} {m x : ℕ} (hx : 0 < x)
    (ha : ∑ i ∈ range m, a i * c i = x) : ∃ i < m, 1 ≤ a i := by
  by_contra h
  push Not at h
  have : ∑ i ∈ range m, a i * c i = 0 :=
    sum_eq_zero fun i hi => by rw [Nat.lt_one_iff.1 (h i (mem_range.1 hi)), zero_mul]
  omega

-- A way of paying a positive amount with a single coin pays a coin.
private theorem eq_coin_of_sum_le_one {c a : ℕ → ℕ} {m x : ℕ} (hx : 0 < x)
    (ha : ∑ i ∈ range m, a i * c i = x) (h1 : ∑ i ∈ range m, a i ≤ 1) :
    ∃ i < m, x = c i := by
  obtain ⟨i, hi, hai⟩ := exists_pos_of_sum hx ha
  have hrest : ∀ j ∈ range m, j ≠ i → a j = 0 := by
    intro j hj hji
    rw [← add_sum_erase _ _ (mem_range.2 hi)] at h1
    have h2 : a j ≤ ∑ k ∈ (range m).erase i, a k :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨hji, hj⟩)
    omega
  refine ⟨i, hi, ?_⟩
  rw [← ha, sum_eq_single i (fun j hj hji => by rw [hrest j hj hji, zero_mul])
    (fun h => absurd (mem_range.2 hi) h)]
  have hle : a i ≤ ∑ j ∈ range m, a j := single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
    (mem_range.2 hi)
  have : a i = 1 := by omega
  rw [this, one_mul]

/-- **For $m \ge 3$ coins $1 = c_1 < \dots < c_m$, the smallest amount on which greedy is not
optimal, if there is one, lies strictly between $c_3 + 1$ and $c_{m-1} + c_m$.** For every natural
number $m \ge 3$ and coins of values $c_0 = 1 < c_1 < \dots < c_{m-1}$, numbered from $0$ here,
every amount $x$ on which greedy is not optimal, while it is optimal on every smaller amount,
satisfies $c_2 + 1 < x < c_{m-2} + c_{m-1}$.

Source: in substance, Theorem 1 of D. Kozen and S. Zaks, *Optimal bounds for the change-making
problem*, Theoretical Computer Science 123 (1994), 377–388. -/
theorem lt_and_lt_of_isCounterexample {c : ℕ → ℕ} {m : ℕ} (hm : 3 ≤ m) (h0 : c 0 = 1)
    (hc : StrictMonoOn c (Set.Iio m)) {x : ℕ} (hx : IsCounterexample c m x)
    (hmin : ∀ y < x, ¬ IsCounterexample c m y) :
    c 2 + 1 < x ∧ x < c (m - 2) + c (m - 1) := by
  have hmono : ∀ i j, i < j → j < m → c i < c j := fun i j hij hj =>
    hc (by simp; omega) (by simp; omega) hij
  have hpos : ∀ i, i < m → 1 ≤ c i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · omega
    · have := hmono 0 i hi0 hi; omega
  have hc1 : 2 ≤ c 1 := by have := hmono 0 1 (by norm_num) (by omega); omega
  have hc2 : c 1 < c 2 := hmono 1 2 (by norm_num) (by omega)
  obtain ⟨a, ha, hlt⟩ := hx
  constructor
  · -- the lower bound: greedy is optimal on every amount up to `c 2 + 1`
    by_contra hle
    push Not at hle
    have hx0 : 0 < x := by
      by_contra h0'
      have : x = 0 := by omega
      subst this
      rw [greedy_zero] at hlt
      omega
    rcases lt_trichotomy x (c 2) with hlt2 | heq2 | hgt2
    · -- only the coins `1` and `c 1` fit
      have hg : greedy c m x = x / c 1 + x % c 1 := by
        rw [greedy_of_lt c (j := 2) (by omega) fun i hi him => lt_of_lt_of_le hlt2
          (by rcases eq_or_lt_of_le hi with h | h
              · rw [← h]
              · exact (hmono 2 i h him).le)]
        simp [greedy, h0]
      have hzero : ∀ i ∈ range m, 2 ≤ i → a i = 0 := by
        intro i hi h2
        by_contra hne
        have hci : c 2 ≤ c i := by
          rcases eq_or_lt_of_le h2 with h | h
          · rw [← h]
          · exact (hmono 2 i h (mem_range.1 hi)).le
        have : c i ≤ a i * c i := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
        have : a i * c i ≤ x :=
          ha ▸ single_le_sum (f := fun i => a i * c i) (fun _ _ => Nat.zero_le _) hi
        omega
      have hsplit : ∀ f : ℕ → ℕ, ∑ i ∈ range m, a i * f i = a 0 * f 0 + a 1 * f 1 := by
        intro f
        have : range m = insert 0 (insert 1 ((range m).filter (2 ≤ ·))) := by
          ext i; simp only [mem_insert, mem_filter, mem_range]; omega
        rw [this, sum_insert (by simp), sum_insert (by simp), sum_eq_zero fun i hi => by
          rw [hzero i (by simp at hi ⊢; omega) (by simp at hi; omega), zero_mul], add_zero]
      have hx' := ha
      rw [hsplit, h0, mul_one] at hx'
      have hn := hsplit (fun _ => 1)
      simp only [mul_one] at hn
      rw [hn, hg] at hlt
      have hq : a 1 ≤ x / c 1 := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      have hd := Nat.div_add_mod x (c 1)
      nlinarith
    · -- one coin pays `c 2`
      rw [heq2, greedy_coin hc (by omega) (by omega)] at hlt
      obtain ⟨i, hi, hai⟩ := exists_pos_of_sum hx0 ha
      have := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.2 hi)
      omega
    · -- the amount `c 2 + 1`
      have hx1 : x = c 2 + 1 := by omega
      by_cases hcoin : ∃ i < m, x = c i
      · obtain ⟨i, hi, hxi⟩ := hcoin
        rw [hxi, greedy_coin hc hi (hpos i hi)] at hlt
        obtain ⟨j, hj, haj⟩ := exists_pos_of_sum hx0 ha
        have := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
        omega
      · have hg : greedy c m x = 2 := by
          rw [greedy_of_lt c (j := 3) hm fun i hi him => by
            have h1 := hmono 2 i (by omega) him
            have h2 : x ≠ c i := fun h => hcoin ⟨i, him, h⟩
            omega]
          have hdiv : x / c 2 = 1 := by
            rw [hx1, Nat.add_div_of_dvd_right ⟨1, by ring⟩ , Nat.div_self (by omega),
              Nat.div_eq_of_lt (by omega)]
          have hmod : x % c 2 = 1 := by
            rw [hx1, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt (by omega : 1 < c 2)]
          simp only [greedy, hdiv, hmod, h0, Nat.div_eq_of_lt (by omega : 1 < c 1),
            Nat.mod_eq_of_lt (by omega : 1 < c 1), Nat.div_one]
        rw [hg] at hlt
        have : ∑ i ∈ range m, a i ≤ 1 := by omega
        exact hcoin (eq_coin_of_sum_le_one hx0 ha this)
  · -- the upper bound
    by_contra hge
    push Not at hge
    have hTm : m - 1 < m := by omega
    have hcT := hpos (m - 1) hTm
    have hxT : c (m - 1) ≤ x := by have := hpos (m - 2) (by omega); omega
    have hkey := greedy_sub_top (c := c) (by omega : 1 ≤ m) (by omega) hxT
    have hmT := hmin (x - c (m - 1)) (by omega)
    simp only [IsCounterexample, not_exists, not_and, not_lt] at hmT
    rcases Nat.eq_zero_or_pos (a (m - 1)) with haT | haT
    · obtain ⟨i, hi, hai⟩ := exists_pos_of_sum (by omega) ha
      have hiT : i ≠ m - 1 := by rintro rfl; omega
      have hci : c i ≤ c (m - 2) := by
        rcases eq_or_lt_of_le (show i ≤ m - 2 by omega) with h | h
        · rw [h]
        · exact (hmono i (m - 2) h (by omega)).le
      set y := x - c i with hy
      have hmy := hmin y (by have := hpos i hi; omega)
      simp only [IsCounterexample, not_exists, not_and, not_lt] at hmy
      have hb1 := sum_update_sub a c hi hai
      have hb2 := sum_update_sub a (fun _ => 1) hi hai
      simp only [mul_one] at hb2
      have hgy := hmy (Function.update a i (a i - 1)) (by omega)
      have hyT : c (m - 1) ≤ y := by omega
      have hky := greedy_sub_top (c := c) (by omega : 1 ≤ m) (by omega) hyT
      obtain ⟨g, hg, hgn⟩ := exists_greedy h0 m (by omega) (y - c (m - 1))
      have hg1 := sum_update_add g c hi
      have hg2 := sum_update_add g (fun _ => 1) hi
      simp only [mul_one] at hg2
      have := hmT (Function.update g i (g i + 1)) (by rw [hg1, hg]; omega)
      omega
    · have hb1 := sum_update_sub a c hTm haT
      have hb2 := sum_update_sub a (fun _ => 1) hTm haT
      simp only [mul_one] at hb2
      have := hmT (Function.update a (m - 1) (a (m - 1) - 1)) (by omega)
      omega

/-- **For $m \ge 3$ coins $1 = c_1 < \dots < c_m$, greedy is optimal on every amount exactly when it
is optimal on the amounts strictly between $c_3 + 1$ and $c_{m-1} + c_m$.** For every natural number
$m \ge 3$ and coins of values $c_0 = 1 < c_1 < \dots < c_{m-1}$, numbered from $0$ here, greedy is
optimal on every amount if and only if it is optimal on every amount $x$ with
$c_2 + 1 < x < c_{m-2} + c_{m-1}$.

Source: in substance, D. Kozen and S. Zaks, *Optimal bounds for the change-making problem*,
Theoretical Computer Science 123 (1994), 377–388. -/
theorem forall_not_isCounterexample_iff {c : ℕ → ℕ} {m : ℕ} (hm : 3 ≤ m) (h0 : c 0 = 1)
    (hc : StrictMonoOn c (Set.Iio m)) :
    (∀ x, ¬ IsCounterexample c m x) ↔
      ∀ x, c 2 + 1 < x → x < c (m - 2) + c (m - 1) → ¬ IsCounterexample c m x := by
  classical
  refine ⟨fun h x _ _ => h x, fun h x hx => ?_⟩
  have hex : ∃ x, IsCounterexample c m x := ⟨x, hx⟩
  have hb := lt_and_lt_of_isCounterexample hm h0 hc (Nat.find_spec hex)
    fun y hy => Nat.find_min hex hy
  exact h _ hb.1 hb.2 (Nat.find_spec hex)

end Cslib.Algorithms.Lean.CanonicalCoinSystems
