/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesAtLeastCoprimePairsCountAsymp

open Finset MetaMathlibExt

namespace MathlibExtTest.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesAtLeastCoprimePairsCountAsymp

/-- For pairs, the only index pair `i < j` is `(0, 1)`. -/
private lemma edges_two :
    (univ.filter fun e : Fin 2 × Fin 2 => e.1 < e.2) = {((0 : Fin 2), (1 : Fin 2))} := by
  decide

/-- A pair has at least one coprime pair exactly when its two entries are coprime. -/
private lemma one_le_coprimePairCount_two (n : Fin 2 → ℕ) :
    1 ≤ coprimePairCount n ↔ Nat.Coprime (n 0) (n 1) := by
  unfold coprimePairCount
  rw [edges_two, filter_singleton]
  split_ifs with hc
  · exact iff_of_true le_rfl hc
  · exact iff_of_false (by simp) hc

/-- Case `k = 2`, `r = 1`: the number of coprime pairs in `{1, …, N}²` is
`A N² + O(N log N)`, where `A` is the coprimality density of the single-edge graph. -/
example : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    |((Fintype.piFinset (fun _ : Fin 2 => Icc 1 N)).filter
        fun n => Nat.Coprime (n 0) (n 1)).card -
      coprimalityDensity ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) * (N : ℝ) ^ 2|
      ≤ C * N * Real.log N := by
  obtain ⟨C, hC⟩ := at_least_coprime_pairs_count_asymp (k := 2) le_rfl 1 le_rfl
  refine ⟨C, fun N hN => ?_⟩
  have h := hC N hN
  have hfilter : ((Fintype.piFinset (fun _ : Fin 2 => Icc 1 N)).filter
      fun n => 1 ≤ coprimePairCount n) = (Fintype.piFinset (fun _ : Fin 2 => Icc 1 N)).filter
        fun n => Nat.Coprime (n 0) (n 1) :=
    filter_congr fun n _ => one_le_coprimePairCount_two n
  rw [hfilter, edges_two, show 2 * (2 - 1) / 2 = 1 from rfl, Icc_self, sum_singleton,
    powersetCard_one, sum_map] at h
  simpa using h

/-- Case `k = 3`, `r = 2`: the triples in `{1, …, N}³` with at least two coprime pairs, with
the constant `∑_{|E| = 2} A_E - 2 A_{K_3}`. -/
example : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    |((Fintype.piFinset (fun _ : Fin 3 => Icc 1 N)).filter
        fun n => 2 ≤ coprimePairCount n).card -
      (∑ j ∈ Icc (2 : ℕ) 3, (-1 : ℝ) ^ (j - 2) * ((j - 1 : ℕ) : ℝ) *
        ∑ E ∈ (univ.filter fun e : Fin 3 × Fin 3 => e.1 < e.2).powersetCard j,
          coprimalityDensity E) * (N : ℝ) ^ 3|
      ≤ C * (N : ℝ) ^ 2 * Real.log N ^ 2 := by
  simpa using at_least_coprime_pairs_count_asymp (k := 3) (by norm_num) 2 (by norm_num)

/-- Case `k = 3`, `r = 3`: the pairwise coprime triples in `{1, …, N}³` are
`A_{K_3} N³ + O(N² (log N)²)`, with `A_{K_3}` the density of the complete graph. -/
example : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    |((Fintype.piFinset (fun _ : Fin 3 => Icc 1 N)).filter
        fun n => 3 ≤ coprimePairCount n).card -
      (∑ E ∈ (univ.filter fun e : Fin 3 × Fin 3 => e.1 < e.2).powersetCard 3,
          coprimalityDensity E) * (N : ℝ) ^ 3|
      ≤ C * (N : ℝ) ^ 2 * Real.log N ^ 2 := by
  simpa using at_least_coprime_pairs_count_asymp (k := 3) (by norm_num) 3 (by norm_num)

end MathlibExtTest.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesAtLeastCoprimePairsCountAsymp
