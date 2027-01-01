/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Counting products of powers

Taking logarithms turns the product constraint into a weighted sum constraint. Slicing by the
first exponent reduces the dimension by one; consecutive powers bound the slice counts by a
telescoping sum.
-/

open Finset

namespace QuasiMonteCarlo

-- Enumerate in a finite box; the sum constraint already implies its upper bounds.
private noncomputable def simplex {k : ℕ} (c : Fin k → ℝ) (M : ℝ) : Finset (Fin k → ℕ) := by
  classical
  exact (Fintype.piFinset fun i ↦ Ico 1 (⌊M / c i⌋₊ + 1)).filter fun j ↦ ∑ i, (j i : ℝ) * c i ≤ M

private lemma mem_simplex {k : ℕ} {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) {M : ℝ}
    {j : Fin k → ℕ} : j ∈ simplex c M ↔ (∀ i, 1 ≤ j i) ∧ ∑ i, (j i : ℝ) * c i ≤ M := by
  classical
  simp only [simplex, mem_filter, Fintype.mem_piFinset, mem_Ico, Nat.lt_succ_iff]
  refine ⟨fun ⟨hb, hs⟩ ↦ ⟨fun i ↦ (hb i).1, hs⟩, fun ⟨hj, hs⟩ ↦ ⟨fun i ↦ ⟨hj i, ?_⟩, hs⟩⟩
  exact Nat.le_floor ((le_div_iff₀ (hc i)).2 ((single_le_sum
    (f := fun t ↦ (j t : ℝ) * c t) (fun t _ ↦ mul_nonneg (Nat.cast_nonneg _) (hc t).le)
    (mem_univ i)).trans hs))

private lemma coord_mem {k : ℕ} {c : Fin k → ℝ} {M : ℝ} {j : Fin k → ℕ}
    (hj : j ∈ simplex c M) (i : Fin k) : j i ∈ Ico 1 (⌊M / c i⌋₊ + 1) := by
  classical
  exact Fintype.mem_piFinset.mp (mem_filter.mp hj).1 i

-- Dropping the first coordinate is injective on each slice.
private lemma card_slice_le {k : ℕ} {c : Fin (k + 1) → ℝ} (hc : ∀ i, 0 < c i) (M : ℝ) (m : ℕ) :
    ((simplex c M).filter fun j ↦ j 0 = m).card ≤ (simplex (Fin.tail c) (M - m * c 0)).card := by
  classical
  apply card_le_card_of_injOn Fin.tail
  · intro j hj
    obtain ⟨hs, hm⟩ := mem_filter.mp hj
    obtain ⟨hpos, hsum⟩ := (mem_simplex hc).mp hs
    rw [Fin.sum_univ_succ, hm] at hsum
    exact (mem_simplex (fun i ↦ hc i.succ)).mpr
      ⟨fun i ↦ hpos i.succ, le_sub_iff_add_le'.mpr hsum⟩
  · intro a ha b hb heq
    exact (Fin.cons_self_tail a).symm.trans ((Fin.cons_inj.mpr
      ⟨(mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm, heq⟩).trans (Fin.cons_self_tail b))

-- The loss in the (k+1)st power on each step of length c pays for that slice.
private lemma sum_slice_powers (k : ℕ) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) :
    ∑ m ∈ Ico 1 (⌊M / c⌋₊ + 1), (M - m * c) ^ k ≤ M ^ (k + 1) / ((k + 1 : ℝ) * c) := by
  let r (m : ℕ) := M - m * c
  have hr {m : ℕ} (hm : m ≤ ⌊M / c⌋₊) : 0 ≤ r m :=
    sub_nonneg.mpr ((le_div_iff₀ hc).mp ((Nat.cast_le.mpr hm).trans
      (Nat.floor_le (div_nonneg hM hc.le))))
  rw [le_div_iff₀ (by positivity), sum_Ico_eq_sum_range, Nat.add_sub_cancel, sum_mul]
  calc
    _ ≤ ∑ m ∈ range ⌊M / c⌋₊, (r m ^ (k + 1) - r (m + 1) ^ (k + 1)) := by
      apply sum_le_sum
      intro m hm
      have hnext := hr (Nat.succ_le_of_lt (mem_range.mp hm))
      have hstep : r (m + 1) + c = r m := by simp [r]; ring
      have hpow := pow_add_mul_le_add_pow hnext (b := c) (by positivity) (k + 1)
      rw [hstep, Nat.add_sub_cancel] at hpow
      rw [Nat.add_comm 1 m]
      change r (m + 1) ^ k * ((k + 1 : ℝ) * c) ≤ _
      push_cast at hpow
      linarith only [hpow]
    _ ≤ _ := by
      rw [sum_range_sub' (fun m ↦ r m ^ (k + 1))]
      simpa [r] using sub_le_self (r 0 ^ (k + 1)) (pow_nonneg (hr le_rfl) (k + 1))

private lemma card_simplex_le {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ) (hc : ∀ i, 0 < c i)
    (M : ℝ) (hM : 0 ≤ M) : ((simplex c M).card : ℝ) ≤ M ^ k / (k.factorial * ∏ i, c i) := by
  induction k, hk using Nat.le_induction generalizing M with
  | base =>
    have hcard := card_le_card_of_injOn (fun j : Fin 1 → ℕ ↦ j 0) (fun j hj ↦ coord_mem hj 0)
      (fun a _ b _ heq ↦ funext fun i ↦ (Subsingleton.elim i 0) ▸ heq) (s := simplex c M)
    simp only [Nat.card_Ico, Nat.add_sub_cancel] at hcard
    simpa using (Nat.cast_le.mpr hcard).trans (Nat.floor_le (div_nonneg hM (hc 0).le))
  | succ k _ ih =>
    let D : ℝ := k.factorial * ∏ i, Fin.tail c i
    have hD : 0 < D := mul_pos (Nat.cast_pos.mpr k.factorial_pos) (prod_pos fun i _ ↦ hc i.succ)
    have hcard := card_eq_sum_card_fiberwise (s := simplex c M) (f := fun j ↦ j 0)
      (fun j hj ↦ coord_mem hj 0)
    rw [hcard, Nat.cast_sum]
    calc
      _ ≤ ∑ m ∈ Ico 1 (⌊M / c 0⌋₊ + 1), (M - m * c 0) ^ k / D := by
        apply sum_le_sum
        intro m hm
        have hle := (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_Ico.mp hm).2)).trans
          (Nat.floor_le (div_nonneg hM (hc 0).le))
        exact (Nat.cast_le.mpr (card_slice_le hc M m)).trans (ih (Fin.tail c) (fun i ↦ hc i.succ)
          _ (sub_nonneg.mpr ((le_div_iff₀ (hc 0)).mp hle)))
      _ ≤ (M ^ (k + 1) / ((k + 1 : ℝ) * c 0)) / D := by
        rw [← sum_div]
        exact div_le_div_of_nonneg_right (sum_slice_powers k hM (hc 0)) hD.le
      _ = _ := by
        rw [div_div, Nat.factorial_succ, Fin.prod_univ_succ]
        push_cast
        dsimp [D, Fin.tail]
        congr 1
        ring

/-- **Counting products of powers below a bound.** For integers $k,n\ge 1$ and bases
$b_1,\ldots,b_k\ge 2$, the number of positive integer tuples $(j_1,\ldots,j_k)$ satisfying
$\prod_i b_i^{j_i}\le n$ is at most $\frac{1}{k!}\prod_i\frac{\log n}{\log b_i}$.

Source: [H. Faure and C. Lemieux, *Low-discrepancy sequences: Atanassov's methods revisited*
(§2, (3), p. 4)][faureLemieux2017atanassov]. -/
public theorem ncard_prod_pow_le {k : ℕ} (hk : 1 ≤ k) (b : Fin k → ℕ) (hb : ∀ i, 2 ≤ b i)
    (n : ℕ) (hn : 1 ≤ n) :
    (({j : Fin k → ℕ | (∀ i, 1 ≤ j i) ∧ ∏ i, b i ^ j i ≤ n} : Set _).ncard : ℝ) ≤
      1 / (k.factorial : ℝ) * ∏ i, (Real.log n / Real.log (b i)) := by
  let c (i : Fin k) := Real.log (b i)
  have hbase (i : Fin k) : 1 < (b i : ℝ) := by exact_mod_cast hb i
  have hc (i : Fin k) : 0 < c i := Real.log_pos (hbase i)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hset : {j : Fin k → ℕ | (∀ i, 1 ≤ j i) ∧ ∏ i, b i ^ j i ≤ n} =
      (simplex c (Real.log n) : Set _) := by
    ext j
    rw [Set.mem_ofPred_eq, mem_coe, mem_simplex hc]
    apply and_congr_right
    intro _
    have hp (i : Fin k) : 0 < (b i : ℝ) ^ j i := pow_pos (zero_lt_one.trans (hbase i)) _
    rw [← Nat.cast_le (α := ℝ), Nat.cast_prod]
    simp only [Nat.cast_pow]
    rw [← Real.log_le_log_iff (prod_pos fun i _ ↦ hp i) (zero_lt_one.trans_le hn'),
      Real.log_prod (fun i _ ↦ (hp i).ne')]
    simp only [Real.log_pow, c]
  rw [hset, Set.ncard_coe_finset, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  simpa only [div_eq_mul_inv, mul_inv_rev, c, one_mul, mul_comm, mul_left_comm, mul_assoc] using
    card_simplex_le hk c hc (Real.log n) (Real.log_nonneg hn')

end QuasiMonteCarlo
