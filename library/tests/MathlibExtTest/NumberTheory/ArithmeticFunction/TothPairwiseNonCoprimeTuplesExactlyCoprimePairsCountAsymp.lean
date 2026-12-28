/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesExactlyCoprimePairsCountAsymp

open Finset MetaMathlibExt

namespace MathlibExtTest.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesExactlyCoprimePairsCountAsymp

/-- For pairs, the only index pair `i < j` is `(0, 1)`. -/
private lemma edges_two :
    (univ.filter fun e : Fin 2 × Fin 2 => e.1 < e.2) = {((0 : Fin 2), (1 : Fin 2))} := by
  decide

/-- A pair has one coprime pair exactly when its two entries are coprime. -/
private lemma coprimePairCount_two (n : Fin 2 → ℕ) :
    coprimePairCount n = if Nat.Coprime (n 0) (n 1) then 1 else 0 := by
  unfold coprimePairCount
  rw [edges_two, filter_singleton]
  split_ifs <;> rfl

/-- Case `r = 1`, `k = 2`: the number of coprime pairs in `{1, …, N}²` is
`A N² + O(N log N)`, where `A` is the coprimality density of the single-edge graph. -/
example : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    |((Fintype.piFinset (fun _ : Fin 2 => Icc 1 N)).filter
        fun n => Nat.Coprime (n 0) (n 1)).card -
      coprimalityDensity ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) * (N : ℝ) ^ 2|
      ≤ C * N * Real.log N := by
  obtain ⟨C, hC⟩ := exactly_coprime_pairs_count_asymp (k := 2) le_rfl 1
  refine ⟨C, fun N hN => ?_⟩
  have h := hC N hN
  have hfilter : ((Fintype.piFinset (fun _ : Fin 2 => Icc 1 N)).filter
      fun n => coprimePairCount n = 1) = (Fintype.piFinset (fun _ : Fin 2 => Icc 1 N)).filter
        fun n => Nat.Coprime (n 0) (n 1) := by
    apply filter_congr
    intro n _
    rw [coprimePairCount_two]
    split_ifs with hc
    · exact iff_of_true rfl hc
    · exact iff_of_false (by norm_num) hc
  rw [hfilter, edges_two, show 2 * (2 - 1) / 2 = 1 from rfl, Icc_self, sum_singleton,
    powersetCard_one, sum_map] at h
  simpa using h

/-- Case `r = 0`, `k = 2`: the number of non-coprime pairs in `{1, …, N}²` is
`(1 - A) N² + O(N log N)`, where `A` is the coprimality density of the single-edge graph. -/
example : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    |((Fintype.piFinset (fun _ : Fin 2 => Icc 1 N)).filter
        fun n => ¬ Nat.Coprime (n 0) (n 1)).card -
      (1 - coprimalityDensity ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2))) *
        (N : ℝ) ^ 2|
      ≤ C * N * Real.log N := by
  obtain ⟨C, hC⟩ := exactly_coprime_pairs_count_asymp (k := 2) le_rfl 0
  refine ⟨C, fun N hN => ?_⟩
  have h := hC N hN
  have hfilter : ((Fintype.piFinset (fun _ : Fin 2 => Icc 1 N)).filter
      fun n => coprimePairCount n = 0) = (Fintype.piFinset (fun _ : Fin 2 => Icc 1 N)).filter
        fun n => ¬ Nat.Coprime (n 0) (n 1) := by
    apply filter_congr
    intro n _
    rw [coprimePairCount_two]
    split_ifs with hc
    · exact iff_of_false (by norm_num) (not_not_intro hc)
    · exact iff_of_true rfl hc
  have hIcc : Icc 0 (2 * (2 - 1) / 2) = {0, 1} := by decide
  rw [hfilter, edges_two, hIcc, sum_pair zero_ne_one, powersetCard_zero, powersetCard_one,
    sum_map, sum_singleton, sum_singleton, coprimalityDensity_empty] at h
  simpa [sub_eq_add_neg] using h

/-- Case `r = 1`, `k = 3`: the triples in `{1, …, N}³` with exactly one coprime pair. -/
example : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    |((Fintype.piFinset (fun _ : Fin 3 => Icc 1 N)).filter
        fun n => coprimePairCount n = 1).card -
      (∑ j ∈ Icc (1 : ℕ) 3, (-1 : ℝ) ^ (j - 1) * ((j : ℕ) : ℝ) *
        ∑ E ∈ (univ.filter fun e : Fin 3 × Fin 3 => e.1 < e.2).powersetCard j,
          coprimalityDensity E) * (N : ℝ) ^ 3|
      ≤ C * (N : ℝ) ^ 2 * Real.log N ^ 2 := by
  simpa using exactly_coprime_pairs_count_asymp (k := 3) (by norm_num) 1

/-- Two disjoint pairs on four vertices: every vertex lies in at most one pair, so the error
term needs only one power of the logarithm. -/
example : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    |(∑ n ∈ Fintype.piFinset (fun _ : Fin 4 => Icc 1 N),
        (coprimalityIndicator ({(0, 1), (2, 3)} : Finset (Fin 4 × Fin 4)) n : ℝ)) -
      coprimalityDensity ({(0, 1), (2, 3)} : Finset (Fin 4 × Fin 4)) * (N : ℝ) ^ 4|
      ≤ C * (N : ℝ) ^ 3 * Real.log N ^ 1 :=
  coprimality_graph_count_asymp_of_degree_le (by norm_num) _ (by decide) (by decide)

end MathlibExtTest.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesExactlyCoprimePairsCountAsymp
