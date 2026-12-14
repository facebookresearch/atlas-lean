/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncation and block errors in the pure sieve

## References

* P. Pollack, [*Not Always Buried Deep*](https://www.pollack-math.net/NABDofficial.pdf),
  Chapter 6, §5, pp. 183, 191–192.
-/

namespace MetaMathlibExt
open Finset

/-- **Truncated inclusion–exclusion at one integer.** For a finite set $S$ of sieving primes,
retain the subsets of size at most $m$ all of whose elements divide $n$, with alternating sign.
The same definition works for any set of natural moduli.

Source: P. Pollack, [*Not Always Buried Deep*](https://www.pollack-math.net/NABDofficial.pdf),
Chapter 6, §5, equation (6.35), p. 183. For prime moduli each subset corresponds to its
squarefree product; allowing arbitrary moduli in the subset version is a generalization here. -/
@[expose] public def brunTruncation (S : Finset ℕ) (m n : ℕ) : ℤ :=
  ∑ j ∈ range (m + 1), ∑ _U ∈ (S.filter (· ∣ n)).powersetCard j, (-1 : ℤ) ^ j

private lemma trunc_succ_count {S : Finset ℕ} {n k : ℕ}
    (h : (S.filter (· ∣ n)).card = k + 1) (m : ℕ) :
    brunTruncation S m n = (-1 : ℤ)^m * k.choose m := by
  simpa only [brunTruncation, sum_const, nsmul_eq_mul, card_powersetCard, h, mul_comm] using
    (Int.alternating_sum_range_choose_eq_choose (m := m) (n := k))

private lemma trunc_empty {S : Finset ℕ} {n : ℕ} (h : S.filter (· ∣ n) = ∅) (m : ℕ) :
    brunTruncation S m n = 1 := by
  simp only [brunTruncation, sum_const, nsmul_eq_mul, card_powersetCard, h, card_empty]
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj; rw [Nat.choose_eq_zero_of_lt (by omega : 0 < j)]; simp
  · simp

private abbrev avoid (S : Finset ℕ) (n : ℕ) : ℤ := if S.filter (· ∣ n) = ∅ then 1 else 0
private abbrev layer (S : Finset ℕ) (m n : ℕ) : ℤ := ((S.filter (· ∣ n)).powersetCard (m+1)).card

/-- **Brun's signed local sieve bounds.** Subtract the indicator of avoiding every member of $S$
from its inclusion–exclusion sum through layer $m$. The difference is nonpositive for odd $m$;
for even $m$ it lies between zero and the size of the next admissible layer.

Source: P. Pollack, [*Not Always Buried Deep*](https://www.pollack-math.net/NABDofficial.pdf),
Chapter 6, §5, Lemmas 6.14–6.15, p. 183. -/
public theorem brun_signed_truncation (S : Finset ℕ) (m n : ℕ) :
    let E := brunTruncation S m n - (if S.filter (· ∣ n) = ∅ then 1 else 0)
    (Even m → 0 ≤ E ∧ E ≤ ((S.filter (· ∣ n)).powersetCard (m+1)).card) ∧
      (Odd m → E ≤ 0) := by
  dsimp only
  by_cases h : S.filter (· ∣ n) = ∅
  · rw [trunc_empty h,ite_eq_left h,sub_self]; exact ⟨fun _ ↦ ⟨le_rfl,by positivity⟩,fun _ ↦ le_rfl⟩
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (Finset.card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))
    rw [ite_eq_right h,sub_zero,trunc_succ_count hk,card_powersetCard,hk,Nat.choose_succ_succ]
    constructor
    · intro hE; rw [hE.neg_one_pow,one_mul]
      exact ⟨by positivity,by exact_mod_cast Nat.le_add_right ..⟩
    · intro hO; rw [hO.neg_one_pow,neg_one_mul]; simp

private lemma prod_delta {ι : Type*} [DecidableEq ι] (I : Finset ι) (x y : ι → ℤ)
    (hx : ∀ i ∈ I, 0 ≤ x i) (hy : ∀ i ∈ I, x i ≤ y i) :
    (∏ i ∈ I, y i) - (∏ i ∈ I, x i) ≤ ∑ i ∈ I, (y i - x i) * ∏ j ∈ I.erase i, y j := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hX i (hi : i ∈ I) := hx i (mem_insert_of_mem hi)
    have hY i (hi : i ∈ I) := hy i (mem_insert_of_mem hi)
    have hA := hy a (mem_insert_self ..); have h₀ := hx a (mem_insert_self ..)
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    have hsum : (∑ i ∈ I, (y i - x i) * ∏ j ∈ (insert a I).erase i, y j) =
        y a * ∑ i ∈ I, (y i-x i) * ∏ j ∈ I.erase i, y j := by
      rw [mul_sum]; apply sum_congr rfl; intro i hi
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm,prod_insert (by simp [ha])]; ring
    rw [hsum]
    have hle := prod_le_prod₀ hX hY
    have hm := mul_le_mul_of_nonneg_left (ih hX hY) (h₀.trans hA)
    have ht := mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hle); nlinarith

private lemma blocks {ι : Type*} [DecidableEq ι] (I : Finset ι) (S : ι → Finset ℕ)
    (m : ι → ℕ) (hm : ∀ i ∈ I, Even (m i)) (n : ℕ) :
    let U i := brunTruncation (S i) (m i) n
    let V := if ∀ i ∈ I, (S i).filter (· ∣ n) = ∅ then (1 : ℤ) else 0
    (∏ i ∈ I, U i) - (∑ i ∈ I, layer (S i) (m i) n * ∏ j ∈ I.erase i, U j) ≤ V ∧
      V ≤ ∏ i ∈ I, U i := by
  classical
  let x i := avoid (S i) n; let y i := brunTruncation (S i) (m i) n
  have H i (hi : i ∈ I) := (brun_signed_truncation (S i) (m i) n).1 (hm i hi)
  have hx i (_hi : i ∈ I) : 0 ≤ x i := by dsimp [x,avoid]; split <;> decide
  have hy i (hi : i ∈ I) : x i ≤ y i := sub_nonneg.mp (H i hi).1
  have hprod : (∏ i ∈ I, x i) = if ∀ i ∈ I, (S i).filter (· ∣ n) = ∅ then (1:ℤ) else 0 := by
    split_ifs with h
    · exact prod_eq_one fun i hi ↦ by dsimp only [x,avoid]; rw [ite_eq_left (h i hi)]
    · simp only [not_forall] at h; obtain ⟨i,hi⟩ := h
      obtain ⟨hi,h⟩ := hi
      exact prod_eq_zero hi (by dsimp only [x,avoid]; rw [ite_eq_right h])
  dsimp only; rw [← hprod]; refine ⟨?_,prod_le_prod₀ hx hy⟩
  have HE := prod_delta I x y hx hy
  have HS : (∑ i ∈ I, (y i - x i) * ∏ j ∈ I.erase i, y j) ≤
      ∑ i ∈ I, layer (S i) (m i) n * ∏ j ∈ I.erase i, y j := by
    apply sum_le_sum; intro i hi
    apply mul_le_mul_of_nonneg_right (H i hi).2 (prod_nonneg (fun j hj ↦ ?_))
    exact (hx j (mem_of_mem_erase hj)).trans (hy j (mem_of_mem_erase hj))
  change (∏ i ∈ I, y i) - _ ≤ ∏ i ∈ I, x i; linarith

/-- **Brun–Hooley block sieve with first omitted layer.** For a finite weighted sample, group
the sieving moduli into blocks and choose an even cutoff in each block. At each sample point, the
product of the block truncations bounds its avoidance indicator from above. Subtracting the sum,
over blocks, of the first omitted layer size times the product of the other block truncations bounds
that indicator from below. Multiplying these pointwise bounds by the sample weights and summing
gives the upper and lower bounds for the total sifted weight.

Source: P. Pollack, [*Not Always Buried Deep*](https://www.pollack-math.net/NABDofficial.pdf),
Chapter 6, §5, Lemma 6.20 and (6.49)–(6.51), pp. 191–192. Nonnegative integral weights and
possibly overlapping blocks of arbitrary moduli are derived here by the same product inequality. -/
public theorem brun_hooley_block_bounds {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (S : ι → Finset ℕ) (m : ι → ℕ) (hm : ∀ i ∈ I, Even (m i)) (A : Finset ℕ) (w : ℕ → ℕ) :
    let U n i := brunTruncation (S i) (m i) n
    let L n i : ℤ := (((S i).filter (· ∣ n)).powersetCard (m i+1)).card
    let V n : ℤ := if ∀ i ∈ I, (S i).filter (· ∣ n) = ∅ then 1 else 0
    (∑ n ∈ A, (w n : ℤ) * ((∏ i ∈ I, U n i) - ∑ i ∈ I, L n i * ∏ j ∈ I.erase i, U n j)) ≤
      (∑ n ∈ A, (w n : ℤ) * V n) ∧ (∑ n ∈ A, (w n : ℤ) * V n) ≤
        ∑ n ∈ A, (w n : ℤ) * ∏ i ∈ I, U n i := by
  exact ⟨sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (blocks I S m hm n).1 (by positivity),
    sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (blocks I S m hm n).2 (by positivity)⟩

end MetaMathlibExt
