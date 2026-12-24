/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1026.lean` (google-deepmind/formal-conjectures, commit
d84b4526a3216805f21a76456e93d47badb13a00):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The weighted Erdős–Szekeres theorem

If `k ≥ 1` and `x₁, …, x_{k²}` are distinct positive reals with sum `1`, some monotone
subsequence has sum at least `1 / k` (`weightedErdosSzekeres_holds`). This is the weighted form
of the Erdős–Szekeres theorem in Erdős Problem 1026.

## Proof

For each index `i`, let `a i` be the largest sum of an increasing subsequence ending at `i`, and
`d i` the largest sum of a decreasing subsequence ending at `i`. If `i < j`, then
`a i + x j ≤ a j` when `x i < x j`, and `d i + x j ≤ d j` when `x i > x j`, by appending `j`.
Hence the squares `(a i - x i, a i] × (d i - x i, d i]`, of area `x i ²`, are pairwise disjoint.
They lie in `[0, A] × [0, D]`, where `A` and `D` are the largest values of `a` and `d`, so
`∑ x i ² ≤ A D`. By the Cauchy–Schwarz inequality `1 = (∑ x i)² ≤ k² ∑ x i²`, so `A` or `D` is
at least `1 / k`, and either is the sum of a monotone subsequence.

## References

* Erdős Problem 1026, https://www.erdosproblems.com/1026.
* J. Tidor, V. Wang and B. Yang, *1-color-avoiding paths, special tournaments, and incidence
  geometry*, arXiv:1608.04153 (2016).
-/

@[expose] public section

open Finset MeasureTheory

namespace MathlibExt.Combinatorics.ErdosProblem1026Wanted

/-- The set of sums over the monotonic subsequences of the sequence `x`. -/
def monotonicSubsequenceSums {n : ℕ} (x : Fin n → ℝ) : Set ℝ :=
  {S | ∃ I : Finset (Fin n),
    (MonotoneOn x ↑I ∨ AntitoneOn x ↑I) ∧ (∑ i ∈ I, x i) = S}

/-- The weighted Erdős–Szekeres form (established). -/
def weightedErdosSzekeres : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (x : Fin (k ^ 2) → ℝ), Function.Injective x →
    (∀ i, 0 < x i) → (∑ i, x i) = 1 →
    ∃ S ∈ monotonicSubsequenceSums x, 1 / (k : ℝ) ≤ S

section Proof

variable {n : ℕ} (x : Fin n → ℝ)

open Classical in
/-- The index sets of the increasing subsequences of `x` that end at `i`. -/
private noncomputable def incSets (i : Fin n) : Finset (Finset (Fin n)) :=
  univ.filter fun I => i ∈ I ∧ (∀ j ∈ I, j ≤ i) ∧ MonotoneOn x ↑I

open Classical in
/-- The index sets of the decreasing subsequences of `x` that end at `i`. -/
private noncomputable def decSets (i : Fin n) : Finset (Finset (Fin n)) :=
  univ.filter fun I => i ∈ I ∧ (∀ j ∈ I, j ≤ i) ∧ AntitoneOn x ↑I

private theorem mem_incSets {i : Fin n} {I : Finset (Fin n)} :
    I ∈ incSets x i ↔ i ∈ I ∧ (∀ j ∈ I, j ≤ i) ∧ MonotoneOn x ↑I := by
  classical
  simp [incSets]

private theorem mem_decSets {i : Fin n} {I : Finset (Fin n)} :
    I ∈ decSets x i ↔ i ∈ I ∧ (∀ j ∈ I, j ≤ i) ∧ AntitoneOn x ↑I := by
  classical
  simp [decSets]

private theorem singleton_mem_incSets (i : Fin n) : {i} ∈ incSets x i := by
  rw [mem_incSets, coe_singleton]
  exact ⟨mem_singleton_self i, fun j hj => (mem_singleton.1 hj).le,
    Set.subsingleton_singleton.monotoneOn x⟩

private theorem singleton_mem_decSets (i : Fin n) : {i} ∈ decSets x i := by
  rw [mem_decSets, coe_singleton]
  exact ⟨mem_singleton_self i, fun j hj => (mem_singleton.1 hj).le,
    Set.subsingleton_singleton.antitoneOn x⟩

/-- The largest sum of an increasing subsequence of `x` ending at `i`. -/
private noncomputable def incWeight (i : Fin n) : ℝ :=
  (incSets x i).sup' ⟨{i}, singleton_mem_incSets x i⟩ fun I => ∑ j ∈ I, x j

/-- The largest sum of a decreasing subsequence of `x` ending at `i`. -/
private noncomputable def decWeight (i : Fin n) : ℝ :=
  (decSets x i).sup' ⟨{i}, singleton_mem_decSets x i⟩ fun I => ∑ j ∈ I, x j

private theorem self_le_incWeight (i : Fin n) : x i ≤ incWeight x i := by
  have h := le_sup' (fun I => ∑ j ∈ I, x j) (singleton_mem_incSets x i)
  rw [sum_singleton] at h
  exact h

private theorem self_le_decWeight (i : Fin n) : x i ≤ decWeight x i := by
  have h := le_sup' (fun I => ∑ j ∈ I, x j) (singleton_mem_decSets x i)
  rw [sum_singleton] at h
  exact h

private theorem incWeight_mem (i : Fin n) : incWeight x i ∈ monotonicSubsequenceSums x := by
  obtain ⟨I, hI, hsum⟩ := exists_mem_eq_sup' ⟨{i}, singleton_mem_incSets x i⟩
    (fun I => ∑ j ∈ I, x j)
  exact ⟨I, Or.inl ((mem_incSets x).1 hI).2.2, hsum.symm⟩

private theorem decWeight_mem (i : Fin n) : decWeight x i ∈ monotonicSubsequenceSums x := by
  obtain ⟨I, hI, hsum⟩ := exists_mem_eq_sup' ⟨{i}, singleton_mem_decSets x i⟩
    (fun I => ∑ j ∈ I, x j)
  exact ⟨I, Or.inr ((mem_decSets x).1 hI).2.2, hsum.symm⟩

/-- Appending `j` to an increasing subsequence ending at `i`. -/
private theorem incWeight_add_le {i j : Fin n} (hij : i < j) (hx : x i < x j) :
    incWeight x i + x j ≤ incWeight x j := by
  obtain ⟨I, hI, hsum⟩ := exists_mem_eq_sup' ⟨{i}, singleton_mem_incSets x i⟩
    (fun I => ∑ j ∈ I, x j)
  obtain ⟨hiI, hle, hmono⟩ := (mem_incSets x).1 hI
  have hjI : j ∉ I := fun hj => (hle j hj).not_gt hij
  have hmem : insert j I ∈ incSets x j := by
    refine (mem_incSets x).2 ⟨mem_insert_self j I, ?_, ?_⟩
    · intro m hm
      rcases mem_insert.1 hm with rfl | hm
      · exact le_rfl
      · exact (hle m hm).trans hij.le
    · intro a ha b hb hab
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact le_rfl
      · exact absurd ((hab.trans (hle b hb)).trans_lt hij) (lt_irrefl _)
      · exact (hmono ha hiI (hle a ha)).trans hx.le
      · exact hmono ha hb hab
  have hle' := le_sup' (fun I => ∑ j ∈ I, x j) hmem
  change incWeight x i = ∑ j ∈ I, x j at hsum
  change ∑ j ∈ insert j I, x j ≤ incWeight x j at hle'
  rw [sum_insert hjI] at hle'
  linarith

/-- Appending `j` to a decreasing subsequence ending at `i`. -/
private theorem decWeight_add_le {i j : Fin n} (hij : i < j) (hx : x j < x i) :
    decWeight x i + x j ≤ decWeight x j := by
  obtain ⟨I, hI, hsum⟩ := exists_mem_eq_sup' ⟨{i}, singleton_mem_decSets x i⟩
    (fun I => ∑ j ∈ I, x j)
  obtain ⟨hiI, hle, hanti⟩ := (mem_decSets x).1 hI
  have hjI : j ∉ I := fun hj => (hle j hj).not_gt hij
  have hmem : insert j I ∈ decSets x j := by
    refine (mem_decSets x).2 ⟨mem_insert_self j I, ?_, ?_⟩
    · intro m hm
      rcases mem_insert.1 hm with rfl | hm
      · exact le_rfl
      · exact (hle m hm).trans hij.le
    · intro a ha b hb hab
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact le_rfl
      · exact absurd ((hab.trans (hle b hb)).trans_lt hij) (lt_irrefl _)
      · exact hx.le.trans (hanti ha hiI (hle a ha))
      · exact hanti ha hb hab
  have hle' := le_sup' (fun I => ∑ j ∈ I, x j) hmem
  change decWeight x i = ∑ j ∈ I, x j at hsum
  change ∑ j ∈ insert j I, x j ≤ decWeight x j at hle'
  rw [sum_insert hjI] at hle'
  linarith

/-- The square attached to the index `i`. -/
private noncomputable def box (i : Fin n) : Set (ℝ × ℝ) :=
  Set.Ioc (incWeight x i - x i) (incWeight x i) ×ˢ Set.Ioc (decWeight x i - x i) (decWeight x i)

private theorem disjoint_box_of_lt (hx : Function.Injective x) {i j : Fin n} (hij : i < j) :
    Disjoint (box x i) (box x j) := by
  rw [Set.disjoint_left]
  rintro p ⟨⟨_, hp1⟩, ⟨_, hp2⟩⟩ ⟨⟨hq1, _⟩, ⟨hq2, _⟩⟩
  rcases lt_or_gt_of_ne (hx.ne hij.ne) with h | h
  · have := incWeight_add_le x hij h
    linarith
  · have := decWeight_add_le x hij h
    linarith

private theorem volume_box (hpos : ∀ i, 0 < x i) (i : Fin n) :
    volume (box x i) = ENNReal.ofReal (x i ^ 2) := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    sub_sub_cancel, sub_sub_cancel, ← ENNReal.ofReal_mul (hpos i).le, sq]

/-- The squares `(a i - x i, a i] × (d i - x i, d i]` give `∑ x i ² ≤ A D`. -/
private theorem sum_sq_le (hx : Function.Injective x) (hpos : ∀ i, 0 < x i) (hn : 0 < n) :
    ∑ i, x i ^ 2 ≤
      (univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (incWeight x)) *
        (univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (decWeight x)) := by
  set A := univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (incWeight x)
  set D := univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (decWeight x)
  have hA : ∀ i, incWeight x i ≤ A := fun i => le_sup' (incWeight x) (mem_univ i)
  have hD : ∀ i, decWeight x i ≤ D := fun i => le_sup' (decWeight x) (mem_univ i)
  have hA0 : 0 ≤ A := (hpos ⟨0, hn⟩).le.trans ((self_le_incWeight x _).trans (hA _))
  have hD0 : 0 ≤ D := (hpos ⟨0, hn⟩).le.trans ((self_le_decWeight x _).trans (hD _))
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin n))) (box x) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact disjoint_box_of_lt x hx h
    · exact (disjoint_box_of_lt x hx h).symm
  have hsub : (⋃ i ∈ (univ : Finset (Fin n)), box x i) ⊆ Set.Icc 0 A ×ˢ Set.Icc 0 D := by
    refine Set.iUnion₂_subset fun i _ => ?_
    rintro p ⟨⟨hp1, hp1'⟩, ⟨hp2, hp2'⟩⟩
    have h1 := self_le_incWeight x i
    have h2 := self_le_decWeight x i
    exact ⟨⟨by linarith, hp1'.trans (hA i)⟩, ⟨by linarith, hp2'.trans (hD i)⟩⟩
  have hmeas := measure_mono (μ := volume) hsub
  have hbig : volume (Set.Icc (0 : ℝ) A ×ˢ Set.Icc (0 : ℝ) D) = ENNReal.ofReal (A * D) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
      sub_zero, ← ENNReal.ofReal_mul hA0]
  rw [measure_biUnion_finset hdisj fun i _ => measurableSet_Ioc.prod measurableSet_Ioc, hbig,
    sum_congr rfl fun i _ => volume_box x hpos i,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg (x i),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA0 hD0)] at hmeas
  exact hmeas

end Proof

/--
Resolved true: All five targets hold. weightedErdosSzekeres is the Tidor-Wang-Yang / Wagner
weighted Erdos-Szekeres theorem (k^2 distinct positive reals summing to 1 have a monotone
subsequence of sum >= 1/k). It gives 1 admissible for all n by padding to the next square with
tiny distinct trailing terms (1/ceil(sqrt n) >= (1-eps)/sqrt n eventually); lowerBoundSqrtTwo
follows by downward closure (also Hanani). upperBoundOne: at square n=k^2, k decreasing blocks
of k nearly equal increasing values have every monotone subsequence sum ~1/k, so no c>1 is
admissible. hananiPartition is Hanani's (sqrt2+o(1))sqrt n monotone partition bound. Encoding
matches upstream verbatim. This records external mathematics; no external Lean proof was
replayed or imported by this migration. This target holds: Target weightedErdosSzekeres holds.
All five targets hold. weightedErdosSzekeres is the Tidor-Wang-Yang / Wagner weighted
Erdos-Szekeres theorem (k^2 distinct positive reals summing to 1 have a monotone subsequence of
sum >= 1/k). It gives 1 admissible for all n by padding to the next square with tiny distinct
trailing terms (1/ceil(sqrt n) >= (1-eps)/sqrt n eventually); lowerBoundSqrtTwo follows by
downward closure (also Hanani). upperBoundOne: at square n=k^2, k decreasing blocks of k nearly
equal increasing values have every monotone subsequence sum ~1/k, so no c>1 is admissible.
hananiPartition is Hanani's (sqrt2+o(1))sqrt n monotone partition bound. Encoding matches
upstream verbatim. Source: Erdos Problems #1026, https://www.erdosproblems.com/1026; J. Tidor,
V. Wang, B. Yang, 1-color-avoiding paths, special tournaments, and incidence geometry (2016),
https://arxiv.org/abs/1608.04153; formal-conjectures erdos_1026 and variants,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1026.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1026`.
-/
theorem weightedErdosSzekeres_holds : weightedErdosSzekeres := by
  unfold weightedErdosSzekeres
  intro k hk x hx hpos hsum
  have hn : 0 < k ^ 2 := pow_pos hk 2
  have hsq := sum_sq_le x hx hpos hn
  set A := univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (incWeight x)
  set D := univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (decWeight x)
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (incWeight x)
  obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (decWeight x)
  change A = incWeight x i at hi
  change D = decWeight x j at hj
  have hA0 : 0 < A := hi ▸ (hpos i).trans_le (self_le_incWeight x i)
  have hD0 : 0 < D := hj ▸ (hpos j).trans_le (self_le_decWeight x j)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  -- Cauchy–Schwarz: `1 = (∑ x i)² ≤ k² ∑ x i²`.
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (k ^ 2)))) (f := x)
  rw [hsum, card_univ, Fintype.card_fin] at hcs
  push_cast at hcs
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hA : A < 1 / k := hi ▸ hcon _ (incWeight_mem x i)
  have hD : D < 1 / k := hj ▸ hcon _ (decWeight_mem x j)
  have hAD : A * D < 1 / k * (1 / k) := mul_lt_mul'' hA hD hA0.le hD0.le
  have : (1 : ℝ) < 1 := by
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (k : ℝ) ^ 2 * ∑ i, x i ^ 2 := hcs
      _ ≤ (k : ℝ) ^ 2 * (A * D) := by gcongr
      _ < (k : ℝ) ^ 2 * (1 / k * (1 / k)) := by gcongr
      _ = 1 := by field_simp
  exact lt_irrefl _ this

end MathlibExt.Combinatorics.ErdosProblem1026Wanted
