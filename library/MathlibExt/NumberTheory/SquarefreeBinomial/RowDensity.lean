/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.NumberTheory.SquarefreeBinomial.RowCounts
import MathlibExt.NumberTheory.SquarefreeBinomial.PeriodicApproximation
import MathlibExt.NumberTheory.SquarefreeBinomial.PeriodicColumns
import Mathlib.Tactic.Linarith

/-!
# Natural density for rows with many squarefree coefficients

Discard the middle columns, pair the two ends of the row by symmetry,
and replace the squarefreeness tests at the left end by periodic tests.
The two uniform tail estimates let the exceptional proportion be made
arbitrarily small.
-/

namespace MathlibExt.NumberTheory.SquarefreeBinomial

open Finset Filter
open MathlibExt.NumberTheory.SquarefreeBinomialDensityErdosProblem378Wanted

private lemma pair_ends {n N K : ℕ} (hn : 2 * K ≤ n) (hn' : n < N)
    (he : n ∉ (Ico K (N + 1)).biUnion fun k => column k N) :
    squarefreeBinomialCount n =
      2 * ((Ico 1 K).filter fun k => Squarefree (n.choose k)).card := by
  let s := (Ico 1 n).filter fun k => Squarefree (n.choose k)
  have hl : s.filter (· < K) = (Ico 1 K).filter (fun k => Squarefree (n.choose k)) := by
    ext k
    simp only [s, mem_filter, mem_Ico]
    grind
  have hmid (k : ℕ) (hk : k ∈ s) (hk' : ¬ k < K) : n - k < K := by
    obtain ⟨hk, hs⟩ := mem_filter.mp hk
    obtain ⟨hk₁, hk₂⟩ := mem_Ico.mp hk
    by_contra! h
    apply he
    rw [mem_biUnion]
    by_cases h₂ : 2 * k ≤ n
    · exact ⟨k, mem_Ico.mpr (by omega), mem_filter.mpr ⟨mem_range.mpr hn', h₂, hs⟩⟩
    · refine ⟨n - k, mem_Ico.mpr (by omega), mem_filter.mpr ⟨mem_range.mpr hn', by omega, ?_⟩⟩
      rwa [Nat.choose_symm hk₂.le]
  have hr : (s.filter (fun k => ¬ k < K)).card = (s.filter (· < K)).card := by
    refine card_bij' (fun k _ => n - k) (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hs, hk'⟩ := mem_filter.mp hk
      obtain ⟨hk₁, hk₂⟩ := mem_Ico.mp (mem_filter.mp hs).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (by omega),
        by rw [Nat.choose_symm hk₂.le]; exact (mem_filter.mp hs).2⟩, hmid k hs hk'⟩
    · intro k hk
      obtain ⟨hs, hk'⟩ := mem_filter.mp hk
      obtain ⟨hk₁, hk₂⟩ := mem_Ico.mp (mem_filter.mp hs).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (by omega),
        by rw [Nat.choose_symm hk₂.le]; exact (mem_filter.mp hs).2⟩, by omega⟩
    · intro k hk
      exact Nat.sub_sub_self (mem_Ico.mp (mem_filter.mp (mem_filter.mp hk).1).1).2.le
    · intro k hk
      exact Nat.sub_sub_self (mem_Ico.mp (mem_filter.mp (mem_filter.mp hk).1).1).2.le
  change s.card = _
  rw [← card_filter_add_card_filter_not (s := s) (· < K), hr, hl, two_mul]

private lemma periodic_rows (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (T : Set ℕ) (D C : ℕ), 0 < D ∧ Function.Periodic (· ∈ T) D ∧
      ∀ N : ℕ, ∃ E : Finset ℕ, (E.card : ℝ) ≤ C + ε * N ∧
        ∀ n < N, n ∉ E → (r ≤ squarefreeBinomialCount n ↔ n ∈ T) := by
  classical
  obtain ⟨K, hk⟩ := (middle_tail (show 0 < ε / 2 by positivity)).exists
  obtain ⟨Z, hz, he⟩ :=
    ((eventually_ge_atTop K).and (square_tail K (show 0 < ε / 2 by positivity))).exists
  let D := K.factorial * Z.factorial ^ 2
  have hd : 0 < D := Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.factorial_pos _) _)
  have hkd : K ≤ D := (Nat.self_le_factorial K).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.factorial_pos _) _))
  let t (n : ℕ) := ((Ico 1 K).filter (passes Z (n + D))).card
  refine ⟨{n | r ≤ 2 * t n}, D, 2 * K, hd, ?_, ?_⟩
  · intro n
    have ht : t (n + D) = t n := by
      refine congrArg Finset.card (filter_congr fun k hk => ?_)
      have h := (mem_Ico.mp hk).2.le
      exact passes_congr h (by omega) (by omega) (Nat.add_mod_right (n + D) D)
    change (r ≤ 2 * t (n + D)) = (r ≤ 2 * t n)
    rw [ht]
  intro N
  let M := (Ico K (N + 1)).biUnion fun k => column k N
  refine ⟨range (2 * K) ∪ M ∪ squareErrors K Z N, ?_, ?_⟩
  · have h := (card_union_le (range (2 * K) ∪ M) (squareErrors K Z N)).trans
      (Nat.add_le_add_right (card_union_le _ _) _)
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_add, Nat.cast_add, card_range]
    have hm : (M.card : ℝ) ≤ ε / 2 * N := hk N
    linarith [he N]
  · intro n hn hbad
    simp only [mem_union, mem_range, not_or, not_lt] at hbad
    have ht : ((Ico 1 K).filter fun k => Squarefree (n.choose k)).card = t n := by
      refine congrArg Finset.card (filter_congr fun k hki => ?_)
      have h := (mem_Ico.mp hki).2
      exact ((passes_congr h.le (by omega) (by omega) (Nat.add_mod_right n D)).trans
        (passes_iff h hz (by omega) hn hbad.2)).symm
    change r ≤ squarefreeBinomialCount n ↔ r ≤ 2 * t n
    rw [pair_ends hbad.1.1 hn hbad.1.2, ht]

end MathlibExt.NumberTheory.SquarefreeBinomial

namespace MathlibExt.NumberTheory.SquarefreeBinomialDensityErdosProblem378Wanted

/--
**Density of rows with many squarefree binomial coefficients exists.**
For every $r$, the set of natural numbers $n$ such that $\binom{n}{k}$ is squarefree for at least
$r$ values $1 \le k < n$ has a natural density.

It asserts the proposition [Erdős Problem 378, first
question](squarefree-binomial-density-exists.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #378, https://www.erdosproblems.com/378 (page read 11
  December 2026, in a stored copy of 28 November 2026).
- A. Granville and O. Ramaré, Explicit bounds on exponential sums and the scarcity of squarefree
  binomial coefficients, Mathematika (1996), 73–107.
-/
public theorem squarefreeBinomialDensityExists_holds : squarefreeBinomialDensityExists :=
  fun r => SquarefreeBinomial.density_of_periodic_tests _ (SquarefreeBinomial.periodic_rows r)

end MathlibExt.NumberTheory.SquarefreeBinomialDensityErdosProblem378Wanted
