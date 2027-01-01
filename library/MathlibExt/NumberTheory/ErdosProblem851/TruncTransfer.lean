/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosProblem851.BrunBlock
public import MathlibExt.NumberTheory.ErdosProblem851.ResidueCount
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-! # Transfer of truncated sieve products from local densities to integer counts -/

namespace MathlibExt.NumberTheory.Brun

open Finset

variable {ι : Type*} [Fintype ι]

private def choices (B : Finset ℕ) (k : ℕ) : Finset (Finset ℕ) := B.powerset.filter (·.card ≤ k)

private theorem card_choices_le (B : Finset ℕ) (k z : ℕ) (hz : 1 ≤ z)
    (hp : ∀ p ∈ B, p.Prime ∧ p ≤ z) : (choices B k).card ≤ z ^ k := by
  let P (t : Finset ℕ) := ∏ p ∈ t, p
  have hspec {t : Finset ℕ} (ht : t ∈ choices B k) : t ⊆ B ∧ t.card ≤ k :=
    ⟨mem_powerset.mp (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
  have pf {t : Finset ℕ} (ht : t ∈ choices B k) : (P t).primeFactors = t :=
    Nat.primeFactors_prod fun p h ↦ (hp p ((hspec ht).1 h)).1
  have h := card_le_card_of_injOn (s := choices B k) (t := Ioc 0 (z ^ k)) P (fun t ht ↦ by
    apply mem_Ioc.mpr
    refine ⟨prod_pos fun p h ↦ (hp p ((hspec ht).1 h)).1.pos, ?_⟩
    calc
      _ ≤ ∏ _p ∈ t, z := prod_le_prod fun p h ↦ (hp p ((hspec ht).1 h)).2
      _ ≤ _ := by rw [prod_const]; exact pow_right_mono₀ hz (hspec ht).2) (fun a ha b hb he ↦ by
    rw [← pf ha, ← pf hb, he])
  simpa using h

private noncomputable def configs (B : ι → Finset ℕ) (k : ι → ℕ) : Finset (ι → Finset ℕ) :=
  open Classical in Fintype.piFinset fun i ↦ choices (B i) (k i)

private def sign (c : ι → Finset ℕ) : ℝ := ∏ i, (-1 : ℝ) ^ (c i).card

private theorem expansion (B : ι → Finset ℕ) (k : ι → ℕ) (g : ℕ → ℝ)
    (hB : Pairwise (fun i j ↦ Disjoint (B i) (B j))) :
    ∏ i, trunc (B i) (k i) g = ∑ c ∈ configs B k, sign c * ∏ p ∈ univ.biUnion c, g p := by
  classical
  simp only [trunc_eq_sum, prod_univ_sum]
  apply sum_congr rfl
  intro c hc
  have hsub (i : ι) : c i ⊆ B i := mem_powerset.mp (mem_filter.mp (Fintype.mem_piFinset.mp hc i)).1
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint c := fun i _ j _ hij ↦
    (hB hij).mono (hsub i) (hsub j)
  rw [prod_biUnion hd, prod_mul_distrib, sign]

private theorem prod_card_le {s : Finset ℕ} (A : (p : ℕ) → Finset (ZMod p))
    (hp : ∀ p ∈ s, p.Prime) : (∏ p ∈ s, ((A p).card : ℝ)) ≤ ∏ p ∈ s, (p : ℝ) := by
  apply prod_le_prod₀ (fun _ _ ↦ by positivity)
  intro p h
  let hp0 : NeZero p := ⟨(hp p h).ne_zero⟩
  exact_mod_cast (card_le_univ (A p)).trans_eq (ZMod.card p)

/-- **Transfer error for a product of truncated block weights.** Let $B_i$ be disjoint finite
blocks of primes, all primes in $B_i$ at most $z_i\ge1$, with truncation degrees $k_i$.
For arbitrary residue sets $A_p$ modulo $p$, sum the product of the truncated block weights
on $0\le n<N$, using local weights $1_{n\bmod p\in A_p}$. The result differs from $N$ times
the product with local weights $|A_p|/p$ by at most $(\prod_i z_i^{k_i})^2$. -/
public theorem trunc_transfer (N : ℕ) (B : ι → Finset ℕ) (k z : ι → ℕ)
    (A : (p : ℕ) → Finset (ZMod p)) (hB : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (hz : ∀ i, 1 ≤ z i) (hp : ∀ i, ∀ p ∈ B i, p.Prime ∧ p ≤ z i) :
    |(∑ n ∈ range N, ∏ i, trunc (B i) (k i) (fun p ↦ if (n : ZMod p) ∈ A p then 1 else 0)) -
      N * ∏ i, trunc (B i) (k i) (fun p ↦ ((A p).card : ℝ) / p)| ≤ (∏ i, (z i : ℝ) ^ k i) ^ 2 := by
  classical
  let C := configs B k
  let D : ℝ := ∏ i, (z i : ℝ) ^ k i
  have hc : (C.card : ℝ) ≤ D := by
    change ((Fintype.piFinset _).card : ℝ) ≤ _
    rw [Fintype.card_piFinset, Nat.cast_prod]
    exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
      exact_mod_cast card_choices_le (B i) (k i) (z i) (hz i) (hp i)
  simp only [expansion B k _ hB, sum_comm (s := range N) (t := configs B k), mul_sum,
    ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _c ∈ C, D := by
      apply sum_le_sum
      intro c hcfg
      have hs (i : ι) : c i ⊆ B i ∧ (c i).card ≤ k i := by
        have hi := mem_filter.mp (Fintype.mem_piFinset.mp hcfg i)
        exact ⟨mem_powerset.mp hi.1, hi.2⟩
      have hprime : ∀ p ∈ univ.biUnion c, Nat.Prime p := by
        intro p hm
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hm
        exact (hp i p ((hs i).1 hi)).1
      have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint c := fun i _ j _ hij ↦
        (hB hij).mono (hs i).1 (hs j).1
      have herr := (abs_card_simultaneous_sub_le N (univ.biUnion c) A hprime).trans
        (prod_card_le A hprime)
      have hsgn : |sign c| = 1 := by simp [sign, abs_prod]
      simp only [prod_boole, ← mul_sum, sum_boole]
      rw [mul_left_comm (N : ℝ) (sign c), ← mul_sub, abs_mul, hsgn, one_mul]
      apply herr.trans
      rw [prod_biUnion hd]
      apply prod_le_prod₀ (fun i _ ↦ prod_nonneg fun _ _ ↦ by positivity)
      intro i _
      calc
        _ ≤ ∏ _p ∈ c i, (z i : ℝ) := prod_le_prod₀ (fun _ _ ↦ by positivity)
          fun p hm ↦ Nat.cast_le.mpr (hp i p ((hs i).1 hm)).2
        _ ≤ _ := by rw [prod_const]; exact pow_right_mono₀ (by exact_mod_cast hz i) (hs i).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, sq]
      exact mul_le_mul_of_nonneg_right hc (by dsimp [D]; positivity)

end MathlibExt.NumberTheory.Brun
