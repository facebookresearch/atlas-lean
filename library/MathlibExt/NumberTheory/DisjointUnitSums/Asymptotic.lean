/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DisjointUnitSums.Cutoffs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The maximum number of disjoint unit sums

The sum over the union is bounded by the harmonic number, so the supremum
over feasible counts is a maximum. The resulting upper bound and the
construction for each fixed loss parameter give the limit after division
by the natural logarithm.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DisjointUnitSums

open EventuallyGreedyEgyptianUnderapproxErdosProblem206Wanted
  renaming unitFractionSum → weight
open Finset Real Filter DisjointUnitSumsCountErdosProblem296Wanted

variable {N k : ℕ}

/-- If `k` pairwise disjoint subsets of `{1, …, N}` each have reciprocal
sum one, then `k` is at most the `N`th harmonic number. -/
theorem count_le_harmonic (h : HasDisjointUnitSums N k) : (k : ℝ) ≤ harmonic N := by
  obtain ⟨A, ha, hm, hd⟩ := h
  have hsum (i) : weight (A i) = 1 := by
    rw [← cast_mass, show mass (A i) = 1 from hm i, Rat.cast_one]
  have hd' : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint A :=
    fun _ _ _ _ h => hd h
  have hu : univ.biUnion A ⊆ Icc 1 N := biUnion_subset.mpr fun i _ => ha i
  calc
    (k : ℝ) = weight (univ.biUnion A) := by
      rw [weight, sum_biUnion hd']
      change (k : ℝ) = ∑ i, weight (A i)
      simp [hsum]
    _ ≤ weight (Icc 1 N) := sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => by positivity
    _ = harmonic N := by simp [weight, harmonic_eq_sum_Icc, one_div]

private theorem counts_bounded (N : ℕ) : BddAbove {k | HasDisjointUnitSums N k} :=
  ⟨⌊(harmonic N : ℝ)⌋₊, fun _ h => Nat.le_floor (count_le_harmonic h)⟩

/-- For every natural number `N`, the supremum `maxDisjointUnitSums N` is attained by a family of
that many pairwise disjoint subsets of `{1, …, N}`, each with reciprocal sum one. -/
theorem maximum_feasible (N : ℕ) : HasDisjointUnitSums N (maxDisjointUnitSums N) := by
  have h : HasDisjointUnitSums N 0 :=
    ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  exact Nat.sSup_mem ⟨0, h⟩ (counts_bounded N)

private theorem lower {a : ℝ} (ha : a < 1) :
    ∀ᶠ N : ℕ in atTop, a < (maxDisjointUnitSums N : ℝ) / log N := by
  let η := min ((1 - a) / 10) (1 / 20)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have h : η < 1 / 10 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hd : 0 < 1 - 5 * η - a := by
    have : η ≤ (1 - a) / 10 := min_le_left _ _
    linarith
  filter_upwards [many_sums hη h,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (1 / (1 - 5 * η - a))]
    with N hN hl
  dsimp only [Function.comp_apply] at hl
  have hl' : 0 < log N := (by positivity : 0 < 1 / (1 - 5 * η - a)).trans hl
  have hk : ⌊(1 - 5 * η) * log N⌋₊ ≤ maxDisjointUnitSums N := le_csSup (counts_bounded N) hN
  rw [lt_div_iff₀ hl']
  linarith only [(div_lt_iff₀ hd).mp hl, Nat.lt_floor_add_one ((1 - 5 * η) * log N),
    Nat.cast_le (α := ℝ) |>.mpr hk]

private theorem upper {b : ℝ} (hb : 1 < b) :
    ∀ᶠ N : ℕ in atTop, (maxDisjointUnitSums N : ℝ) / log N < b := by
  have hd := sub_pos.mpr hb
  filter_upwards [
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (1 / (b - 1))]
    with N hl
  dsimp only [Function.comp_apply] at hl
  have hl' : 0 < log N := (by positivity : 0 < 1 / (b - 1)).trans hl
  rw [div_lt_iff₀ hl']
  exact (count_le_harmonic (maximum_feasible N)).trans_lt
    ((harmonic_le_one_add_log N).trans_lt (by linarith [(div_lt_iff₀ hd).mp hl]))

end MathlibExt.NumberTheory.DisjointUnitSums

namespace MathlibExt.NumberTheory.DisjointUnitSumsCountErdosProblem296Wanted

open Filter Topology Asymptotics

/--
Resolved true: disjointness gives `k(N) ≤ ∑_{n ≤ N} 1/n = log N + O(1)`, and Hunter and Sawhney
observed that Bloom's Theorem 3, applied greedily to the unused integers, gives `k(N) = (1 - o(1))
log N`. erdosproblems.com/296 lists the problem as proved. Source: T. F. Bloom, Erdős Problems,
Problem #296, https://www.erdosproblems.com/296 (status PROVED (LEAN)); P. Erdős and R. L. Graham,
Old and new problems and results in combinatorial number theory (1980); resolution: T. F. Bloom, On
a density conjecture about unit fractions, arXiv:2112.03726 (2021); formalized in Lean 3 by T. F.
Bloom and B. Mehta (github.com/b-mehta/unit-fractions), erdosproblems.com/296: Hunter and Sawhney
observed that Theorem 3 of [Bl21] (A ⊆ [1, N] with ∑_{n∈A} 1/n ≥ C (log log log N / log log N) log N
contains S with ∑_{n∈S} 1/n = 1), with the greedy argument, gives k(N) = (1 - o(1)) log N; k(N) ≤
∑_{n ≤ N} 1/n is trivial, https://www.erdosproblems.com/296.
-/
public theorem maxDisjointUnitSumsAsymptotic_holds : maxDisjointUnitSumsAsymptotic :=
  tendsto_order.2 ⟨fun _ ha => DisjointUnitSums.lower ha, fun _ hb => DisjointUnitSums.upper hb⟩

end MathlibExt.NumberTheory.DisjointUnitSumsCountErdosProblem296Wanted
