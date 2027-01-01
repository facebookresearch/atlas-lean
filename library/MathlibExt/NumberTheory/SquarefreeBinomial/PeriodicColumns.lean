/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.NumberTheory.SquarefreeBinomial.ColumnTail
public import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic tests for a fixed set of columns

The finite test checks squares of primes below a cutoff `Z`. For columns
below `K`, a common period is `K! (Z!)²`. A missed prime at least `Z ≥ K`
can divide only one term of the falling factorial, so its square divides
that term. We need count only positive multiples of the square.
-/

@[expose] public section

open Finset Filter

namespace MathlibExt.NumberTheory.SquarefreeBinomial

/-- No square of a prime below `Z` divides `n.choose k`. -/
def passes (Z n k : ℕ) : Prop :=
  ∀ p ∈ range Z, Nat.Prime p → ¬ p * p ∣ n.choose k

private lemma desc_congr {m n D : ℕ} (h : m ≡ n [MOD D]) {k : ℕ}
    (hm : k ≤ m) (hn : k ≤ n) : m.descFactorial k ≡ n.descFactorial k [MOD D] := by
  induction k with
  | zero => exact Nat.ModEq.refl _
  | succ k ih =>
    rw [Nat.descFactorial, Nat.descFactorial]
    exact (h.sub (by omega : k ≤ m) (by omega : k ≤ n) (Nat.ModEq.refl _)).mul
      (ih (by omega) (by omega))

/-- For `k ≤ K` and `m,n ≥ k` congruent modulo `K! (Z!)²`, the finite
prime tests in column `k` agree. -/
theorem passes_congr {m n K Z k : ℕ} (hk : k ≤ K) (hm : k ≤ m) (hn : k ≤ n)
    (h : m ≡ n [MOD K.factorial * Z.factorial ^ 2]) :
    passes Z m k ↔ passes Z n k := by
  have he := desc_congr h hm hn
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at he
  have hc := Nat.ModEq.mul_left_cancel' (Nat.factorial_ne_zero k)
    (he.of_dvd (Nat.mul_dvd_mul (Nat.factorial_dvd_factorial hk) (dvd_refl _)))
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hp' =>
    not_congr (hc.dvd_iff ?_)
  rw [sq]
  have hd := Nat.dvd_factorial hp'.pos (mem_range.mp hp).le
  exact Nat.mul_dvd_mul hd hd

private lemma square_in_product {p n k : ℕ} (hp : p.Prime) (hk : k ≤ p) (hn : k ≤ n)
    (hd : p * p ∣ n.choose k) : ∃ i ∈ range k, p ^ 2 ∣ n - i := by
  have hf : p ^ 2 ∣ ∏ i ∈ range k, (n - i) := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, sq]
    exact hd.trans (dvd_mul_left _ _)
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => n - i)).mp
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hf)
  have hi' := mem_range.mp hi
  have hcop : p.Coprime (∏ j ∈ (range k).erase i, (n - j)) := by
    refine Nat.Coprime.prod_right fun j hj => hp.coprime_iff_not_dvd.mpr ?_
    obtain ⟨hji, hj'⟩ := mem_erase.mp hj
    rw [mem_range] at hj'
    intro hpj
    rcases lt_or_gt_of_ne hji with h | h
    · have hle := Nat.le_of_dvd (by omega : 0 < n - j - (n - i)) (Nat.dvd_sub hpj hpi)
      omega
    · have hle := Nat.le_of_dvd (by omega : 0 < n - i - (n - j)) (Nat.dvd_sub hpi hpj)
      omega
  rw [← mul_prod_erase _ _ hi] at hf
  exact ⟨i, hi, (hcop.pow_left 2).dvd_of_dvd_mul_right hf⟩

/-- Rows `n < N` with a positive term `n-i` for some `i < K` divisible
by the square of an integer between `Z` and `N` inclusive. -/
def squareErrors (K Z N : ℕ) : Finset ℕ :=
  (range K).biUnion fun i => (Ico Z (N + 1)).biUnion fun p =>
    (range N).filter fun n => i < n ∧ p ^ 2 ∣ n - i

/-- For `k < K ≤ Z` and `K ≤ n < N`, if `n` lies outside
`squareErrors K Z N`, passing the test below `Z` is equivalent to
squarefreeness in column `k`. -/
theorem passes_iff {n k N K Z : ℕ} (hk : k < K) (hz : K ≤ Z) (hn : K ≤ n)
    (hn' : n < N) (he : n ∉ squareErrors K Z N) :
    passes Z n k ↔ Squarefree (n.choose k) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  refine ⟨fun h p hp hd => ?_, fun h p _ hp => h p hp⟩
  have hZ : Z ≤ p := le_of_not_gt fun h' => h p (mem_range.mpr h') hp hd
  obtain ⟨i, hi, hid⟩ := square_in_product hp (by omega : k ≤ p) (by omega : k ≤ n) hd
  rw [mem_range] at hi
  have hp' := Nat.le_of_dvd (by omega : 0 < n - i)
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hid)
  exact he (mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr
    ⟨p, mem_Ico.mpr (by omega), mem_filter.mpr ⟨mem_range.mpr hn', by omega, hid⟩⟩⟩)

/-- Use `Nat.card_multiples` after translating the positive multiples by `i`. -/
private lemma multiples (N i p : ℕ) :
    (((range N).filter fun n => i < n ∧ p ^ 2 ∣ n - i).card : ℝ) ≤
      1 / (p : ℝ) ^ 2 * N := by
  have h : ((range N).filter fun n => i < n ∧ p ^ 2 ∣ n - i).card ≤
      ((range N).filter fun m => p ^ 2 ∣ m + 1).card := by
    refine card_le_card_of_injOn (fun n => n - i - 1) ?_ ?_
    · intro n hn
      obtain ⟨hn, hin, hd⟩ := mem_filter.mp hn
      rw [mem_range] at hn
      change n - i - 1 ∈ (range N).filter (fun m => p ^ 2 ∣ m + 1)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel (by omega)]⟩
    · intro n hn m hm he
      have := (mem_filter.mp hn).2.1
      have := (mem_filter.mp hm).2.1
      dsimp at he
      omega
  rw [Nat.card_multiples] at h
  refine (Nat.cast_le.mpr h).trans ((Nat.cast_div_le (α := ℝ)).trans ?_)
  rw [Nat.cast_pow, div_mul_eq_mul_div, one_mul]

/-- For each fixed `K` and positive `ε`, all sufficiently large cutoffs
`Z` give at most `ε N` rows in `squareErrors K Z N` for every `N`. -/
theorem square_tail (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Z in atTop, ∀ N : ℕ, ((squareErrors K Z N).card : ℝ) ≤ ε * N := by
  have ht : ∀ᶠ Z in atTop, ∀ i ∈ range K, ∀ N : ℕ,
      (((Ico Z (N + 1)).biUnion fun p => (range N).filter fun n =>
        i < n ∧ p ^ 2 ∣ n - i).card : ℝ) ≤ ε / (K + 1) * N := by
    rw [eventually_all_finset]
    intro i _
    exact uniform_union (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
      (fun _ => by positivity) (Eventually.of_forall fun p N => multiples N i p) (by positivity)
  filter_upwards [ht] with Z hz
  intro N
  unfold squareErrors
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun i hi => hz i hi N)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg N)
  field_simp
  linarith

end MathlibExt.NumberTheory.SquarefreeBinomial
