/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Tactic.IntervalCases

/-!
# Splitting a number while preserving its digit sum

Let `p ≥ 2`, `n > 0` and `1 ≤ k ≤ s_p(n)`, where `s_p` is the base-`p` digit sum. Then `n` is a sum of `k`
positive integers whose base-`p` digit sums add up to `s_p(n)`.

## Main declarations

* `Nat.exists_list_sum_eq_digits_sum_eq`
-/

@[expose] public section

private lemma digitSum_one_aux (p : ℕ) : (Nat.digits p 1).sum = 1 := by
  rcases p with _ | _ | p
  · simp
  · simp
  · simp [Nat.div_eq_of_lt (show 1 < p + 1 + 1 by omega)]

private lemma digitSum_mul_p (p j : ℕ) (hp : 0 < p) :
    (Nat.digits p (j * p)).sum = (Nat.digits p j).sum := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  rcases Nat.lt_or_ge p 2 with hp1 | hp
  · obtain rfl : p = 1 := by omega
    simp [Nat.digits_one]
  rw [Nat.digits_def' (by omega : 1 < p) (Nat.mul_pos hj (by omega)),
      List.sum_cons, show j * p % p = 0 from by simp,
      show j * p / p = j from Nat.mul_div_cancel j (by omega : 0 < p),
      Nat.zero_add]

private lemma digitSum_div_p_of_mod_eq_zero (p n : ℕ) (hmod : n % p = 0) :
    (Nat.digits p n).sum = (Nat.digits p (n / p)).sum := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases Nat.lt_or_ge p 2 with hp | hp
  · interval_cases p
    · simp at hmod; omega
    · simp
  rw [Nat.digits_def' (by omega : 1 < p) hn, List.sum_cons, hmod, Nat.zero_add]

private lemma digitSum_sub_one (p n : ℕ) (hmod : 0 < n % p) :
    (Nat.digits p (n - 1)).sum = (Nat.digits p n).sum - 1 := by
  rcases Nat.lt_or_ge p 2 with hp | hp
  · interval_cases p
    · simp at hmod
      rcases n with _ | _ | n
      · omega
      · simp
      · simp
    · have : n % 1 = 0 := Nat.mod_one n
      omega
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp at hmod
    · simp [digitSum_one_aux]
  have hlt : n % p < p := Nat.mod_lt n (by omega)
  have hn1 : 0 < n - 1 := by omega
  rw [Nat.digits_def' (by omega : 1 < p) (by omega : 0 < n),
      Nat.digits_def' (by omega : 1 < p) hn1, List.sum_cons, List.sum_cons]
  have heq_sub : n - 1 = n % p - 1 + p * (n / p) := by
    have := Nat.div_add_mod n p; omega
  have heq1 : (n - 1) % p = n % p - 1 := by
    rw [heq_sub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : n % p - 1 < p)]
  have heq2 : (n - 1) / p = n / p := by
    rw [heq_sub, Nat.add_mul_div_left _ _ (by omega : 0 < p),
        Nat.div_eq_of_lt (by omega : n % p - 1 < p)]
    omega
  rw [heq1, heq2]
  omega

private lemma digitSum_pos_of_pos (p n : ℕ) (hn : 0 < n) :
    0 < (Nat.digits p n).sum := by
  rcases Nat.lt_or_ge p 2 with hp | hp
  · interval_cases p
    · rcases n with _ | n
      · omega
      · simp
    · simp [Nat.digits_one]; omega
  rw [Nat.digits_def' (by omega : 1 < p) hn, List.sum_cons]
  by_cases h : n % p = 0
  · have hd : 0 < n / p := by
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero h
      exact Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
    have := digitSum_pos_of_pos p (n / p) hd
    omega
  · have : 0 < n % p := Nat.pos_of_ne_zero h
    omega
termination_by n
decreasing_by exact Nat.div_lt_self hn (by omega)

private lemma div_p_pos_of_mod_zero (p n : ℕ) (hn : 0 < n) (hmod : n % p = 0) :
    0 < n / p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp at hmod; omega
  exact Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero hmod)) hp

private lemma list_sum_mul_right (l : List ℕ) (c : ℕ) :
    (l.map (· * c)).sum = l.sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Nat.add_mul]

namespace Nat

/-- For `p ≥ 2`, `n > 0` and `0 < k ≤ s_p(n)`, there is a list of `k` positive integers summing to `n` whose
base-`p` digit sums add up to `s_p(n)`. -/
theorem exists_list_sum_eq_digits_sum_eq (p : ℕ) (hp : 2 ≤ p) (n : ℕ) (hn : 0 < n)
    (k : ℕ) (hk1 : 0 < k) (hk2 : k ≤ (Nat.digits p n).sum) :
    ∃ (l : List ℕ), l.length = k ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧
    (l.map (fun j => (Nat.digits p j).sum)).sum = (Nat.digits p n).sum := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    by_cases hk : k = 1
    · subst hk
      exact ⟨[n], rfl, by simp [hn], by simp, by simp⟩
    · have hk2' : 2 ≤ k := by omega
      by_cases hmod : n % p = 0
      · have hdiv := digitSum_div_p_of_mod_eq_zero p n hmod
        have hn' : 0 < n / p := div_p_pos_of_mod_zero p n hn hmod
        have hlt : n / p < n := Nat.div_lt_self hn (by omega)
        have hk2'' : k ≤ (Nat.digits p (n / p)).sum := by rw [← hdiv]; exact hk2
        obtain ⟨l, hl_len, hl_pos, hl_sum, hl_dig⟩ := ih (n / p) hlt hn' k hk1 hk2''
        refine ⟨l.map (· * p), ?_, ?_, ?_, ?_⟩
        · simp [hl_len]
        · intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨y, hy_mem, rfl⟩ := hx
          exact Nat.mul_pos (hl_pos y hy_mem) (by omega)
        · rw [list_sum_mul_right, hl_sum,
              Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]
        · have key : (l.map (· * p)).map (fun j => (Nat.digits p j).sum) =
              l.map (fun j => (Nat.digits p j).sum) := by
            rw [List.map_map]
            apply List.map_congr_left
            intro x hx
            simp only [Function.comp]
            exact digitSum_mul_p p x (by omega)
          rw [key, hl_dig, ← hdiv]
      · have hmod' : 0 < n % p := Nat.pos_of_ne_zero hmod
        have hdig1 := digitSum_one_aux p
        have hn_ge2 : 1 < n := by
          by_contra hle
          push Not at hle
          interval_cases n
          rw [hdig1] at hk2; omega
        have hn1 : 0 < n - 1 := by omega
        have hsub := digitSum_sub_one p n hmod'
        have hsum_pos : 0 < (Nat.digits p n).sum := digitSum_pos_of_pos p n hn
        have hk_sub : k - 1 ≤ (Nat.digits p (n - 1)).sum := by rw [hsub]; omega
        have hlt' : n - 1 < n := by omega
        obtain ⟨l, hl_len, hl_pos, hl_sum, hl_dig⟩ :=
          ih (n - 1) hlt' hn1 (k - 1) (by omega) hk_sub
        refine ⟨1 :: l, ?_, ?_, ?_, ?_⟩
        · simp [hl_len]; omega
        · intro x hx
          simp only [List.mem_cons] at hx
          cases hx with
          | inl h => omega
          | inr h => exact hl_pos x h
        · simp [hl_sum]; omega
        · simp only [List.map_cons, List.sum_cons]
          rw [hdig1, hl_dig, hsub]
          omega

end Nat
