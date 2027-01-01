/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.MultiplicativeLargeSieve

/-!
# Bilinear forms over prime moduli with a hyperbolic cutoff
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

open Finset

private abbrev Twist := Σ r : ℕ, DirichletCharacter ℂ r

open scoped Classical in
/-- The pairs `(r, χ)` with `r` a prime at most `Q` and `χ` a nonprincipal complex
Dirichlet character modulo `r`. -/
noncomputable def twists (Q : ℕ) : Finset (Σ r : ℕ, DirichletCharacter ℂ r) :=
  ((range (Q + 1)).filter Nat.Prime).sigma fun r =>
    (@univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1

private noncomputable def twistSum (M : ℕ) (a : ℕ → ℂ) (i : Twist) : ℂ :=
  ∑ m ∈ range M, a m * i.2 m

private noncomputable def piece (f : ℕ → ℕ) (c : ℕ) (a : ℕ → ℂ) (k m : ℕ) : ℂ :=
  if f m = k + c then a m else 0

private lemma piece_energy (M : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) (c : ℕ) (a : ℕ → ℂ) :
    ∑ k ∈ s, ∑ m ∈ range M, ‖piece f c a k m‖ ^ 2 ≤ ∑ m ∈ range M, ‖a m‖ ^ 2 := by
  rw [sum_comm]
  refine sum_le_sum fun m _ => ?_
  by_cases h : ∃ k ∈ s, f m = k + c
  · obtain ⟨k, hk, he⟩ := h
    rw [sum_eq_single_of_mem k hk]
    · simp [piece, he]
    · intro l _ hl
      simp [piece, he, Ne.symm hl]
  · rw [sum_eq_zero (fun k hk => by simp [piece, show f m ≠ k + c from fun e => h ⟨k, hk, e⟩])]
    exact sq_nonneg _

private lemma piece_sieve (Q M : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) (c : ℕ) (a : ℕ → ℂ) :
    Real.sqrt (∑ p ∈ s ×ˢ twists Q, ‖twistSum M (piece f c a p.1) p.2‖ ^ 2) ≤
      Real.sqrt ((M : ℝ) + 2 * (Q : ℝ) ^ 2) * Real.sqrt (∑ m ∈ range M, ‖a m‖ ^ 2) := by
  rw [← Real.sqrt_mul (by positivity), sum_product]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ k ∈ s, ((M : ℝ) + 2 * (Q : ℝ) ^ 2) *
        ∑ m ∈ range M, ‖piece f c a k m‖ ^ 2 := by
      refine sum_le_sum fun k _ => ?_
      rw [twists, sum_sigma]
      exact large_sieve_prime_moduli Q M (piece f c a k)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (piece_energy M s f c a) (by positivity)

private def evenBlocks (N : ℕ) := (range N).filter fun k => k % 2 = 0

private noncomputable def levelSum (M N : ℕ) (a b : ℕ → ℂ) (K : ℕ → ℕ) (j : ℕ) (i : Twist) : ℂ :=
  ∑ k ∈ evenBlocks N,
    twistSum M (piece (fun m => K m / 2 ^ j) 1 a k) i *
      twistSum N (piece (fun n => n / 2 ^ j) 0 b k) i

private lemma level_bound (Q M N : ℕ) (a b : ℕ → ℂ) (K : ℕ → ℕ) (j : ℕ) :
    ∑ i ∈ twists Q, ‖levelSum M N a b K j i‖ ≤
      Real.sqrt (((M : ℝ) + 2 * (Q : ℝ) ^ 2) * ((N : ℝ) + 2 * (Q : ℝ) ^ 2)) *
        Real.sqrt (∑ m ∈ range M, ‖a m‖ ^ 2) * Real.sqrt (∑ n ∈ range N, ‖b n‖ ^ 2) := by
  let A (p : ℕ × Twist) := ‖twistSum M (piece (fun m => K m / 2 ^ j) 1 a p.1) p.2‖
  let B (p : ℕ × Twist) := ‖twistSum N (piece (fun n => n / 2 ^ j) 0 b p.1) p.2‖
  calc
    _ ≤ ∑ p ∈ evenBlocks N ×ˢ twists Q, A p * B p := by
      rw [sum_product, sum_comm]
      refine sum_le_sum fun i _ => ?_
      exact (norm_sum_le _ _).trans (by simp only [norm_mul, A, B, le_refl])
    _ ≤ _ := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ A B).trans ?_
      rw [Real.sqrt_mul (x := (M : ℝ) + 2 * (Q : ℝ) ^ 2) (by positivity), mul_assoc,
        mul_mul_mul_comm]
      exact mul_le_mul (piece_sieve Q M _ _ 1 a) (piece_sieve Q N _ _ 0 b)
        (by positivity) (by positivity)

-- Comparing successive quotients detects the unique scale at which n and K separate.
private lemma dyadic_prefix {N n K J : ℕ} (hn : n < N) (hK : K < 2 ^ J) (a b : ℂ) :
    (if n < K then a * b else 0) = ∑ j ∈ range J, ∑ k ∈ evenBlocks N,
      (if K / 2 ^ j = k + 1 then a else 0) * (if n / 2 ^ j = k then b else 0) := by
  let F (j : ℕ) := if n / 2 ^ j < K / 2 ^ j then a * b else 0
  have hstep (j : ℕ) : (∑ k ∈ evenBlocks N,
      (if K / 2 ^ j = k + 1 then a else 0) * (if n / 2 ^ j = k then b else 0)) =
      F j - F (j + 1) := by
    have hn' := (Nat.div_le_self n (2 ^ j)).trans_lt hn
    simp only [mul_ite, mul_zero, sum_ite_eq, evenBlocks, mem_filter, mem_range, hn',
      true_and, F, pow_succ, ← Nat.div_div_eq_div_mul]
    split_ifs <;> first | omega | simp
  simp_rw [hstep]
  rw [sum_range_sub']
  simp [F, Nat.div_eq_of_lt hK]

private lemma exists_cutoff (N : ℕ) (X : ℝ) (m : ℕ) :
    ∃ K ≤ N, ∀ n < N, ((m * n : ℕ) : ℝ) ≤ X ↔ n < K := by
  have h : ∃ n : ℕ, ¬(n < N ∧ ((m * n : ℕ) : ℝ) ≤ X) := ⟨N, by simp⟩
  refine ⟨Nat.find h, Nat.find_min' h (by simp), fun n hn => ⟨fun hmn => ?_, fun hlt => ?_⟩⟩
  · refine lt_of_not_ge fun hle => ?_
    exact (Nat.find_spec h) ⟨hle.trans_lt hn,
      (Nat.cast_le.mpr (Nat.mul_le_mul_left m hle)).trans hmn⟩
  · exact (not_not.mp (Nat.find_min h hlt)).2

private lemma sum_levels (M N J : ℕ) (X : ℝ) (a b : ℕ → ℂ) (K : ℕ → ℕ)
    (hK : ∀ m, K m < 2 ^ J) (hcut : ∀ m, ∀ n < N, ((m * n : ℕ) : ℝ) ≤ X ↔ n < K m)
    (i : Twist) :
    (∑ m ∈ range M, ∑ n ∈ (range N).filter (fun n => ((m * n : ℕ) : ℝ) ≤ X),
      a m * b n * i.2 (m * n)) = ∑ j ∈ range J, levelSum M N a b K j i := by
  calc
    _ = ∑ m ∈ range M, ∑ n ∈ range N, ∑ j ∈ range J, ∑ k ∈ evenBlocks N,
        (piece (fun t => K t / 2 ^ j) 1 a k m * i.2 m) *
          (piece (fun t => t / 2 ^ j) 0 b k n * i.2 n) := by
      refine sum_congr rfl fun m _ => ?_
      rw [sum_filter]
      refine sum_congr rfl fun n hn => ?_
      rw [map_mul, mul_mul_mul_comm]
      simpa only [hcut m n (mem_range.mp hn), piece, Nat.add_zero, ite_mul, zero_mul]
        using dyadic_prefix (mem_range.mp hn) (hK m) (a m * i.2 m) (b n * i.2 n)
    _ = _ := by
      simp_rw [sum_comm (s := range N) (t := range J)]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simp_rw [sum_comm (s := range N) (t := evenBlocks N)]
      rw [sum_comm]
      simp only [levelSum, twistSum, sum_mul]
      simp only [mul_sum]

open scoped Classical in
/-- Bilinear large sieve over prime moduli with the cutoff `m n ≤ X`: the sum over primes `r ≤ Q`
and nontrivial characters `χ` modulo `r` of `‖∑_{m<M} ∑_{n<N, m n ≤ X} a m b n χ(m n)‖` is at
most `(log₂ (N + 1) + 2) √((M + 2 Q²) (N + 2 Q²)) ‖a‖₂ ‖b‖₂`. -/
theorem bilinear_hyperbolic (Q M N : ℕ) (X : ℝ) (a b : ℕ → ℂ) :
    ∑ r ∈ (Finset.range (Q + 1)).filter Nat.Prime,
      ∑ χ ∈ (@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1,
        ‖∑ m ∈ Finset.range M, ∑ n ∈ (Finset.range N).filter (fun n => ((m * n : ℕ) : ℝ) ≤ X),
          a m * b n * χ (m * n)‖ ≤
      (Real.logb 2 (N + 1) + 2) *
        Real.sqrt (((M : ℝ) + 2 * (Q : ℝ) ^ 2) * ((N : ℝ) + 2 * (Q : ℝ) ^ 2)) *
        Real.sqrt (∑ m ∈ Finset.range M, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.range N, ‖b n‖ ^ 2) := by
  choose K hKN hcut using exists_cutoff N X
  let J := Nat.log 2 (N + 1) + 1
  have hK (m : ℕ) : K m < 2 ^ J :=
    (hKN m).trans_lt ((Nat.lt_succ_self N).trans (Nat.lt_pow_succ_log_self (by decide) _))
  have hJ : (J : ℝ) ≤ Real.logb 2 (N + 1) + 2 := by
    have h := Real.natLog_le_logb (N + 1) 2
    push_cast at h
    rw [show J = Nat.log 2 (N + 1) + 1 from rfl, Nat.cast_add, Nat.cast_one]
    exact add_le_add h (by norm_num)
  let B := Real.sqrt (((M : ℝ) + 2 * (Q : ℝ) ^ 2) * ((N : ℝ) + 2 * (Q : ℝ) ^ 2)) *
    Real.sqrt (∑ m ∈ range M, ‖a m‖ ^ 2) * Real.sqrt (∑ n ∈ range N, ‖b n‖ ^ 2)
  calc
    _ = ∑ i ∈ twists Q, ‖∑ j ∈ range J, levelSum M N a b K j i‖ := by
      simp_rw [← sum_levels M N J X a b K hK hcut]
      rw [twists, sum_sigma]
    _ ≤ ∑ i ∈ twists Q, ∑ j ∈ range J, ‖levelSum M N a b K j i‖ :=
      sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ _j ∈ range J, B := by
      rw [sum_comm]
      exact sum_le_sum fun j _ => level_bound Q M N a b K j
    _ = (J : ℝ) * B := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (Real.logb 2 (N + 1) + 2) * B := mul_le_mul_of_nonneg_right hJ (by unfold B; positivity)
    _ = _ := by simp only [B, mul_assoc]

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
