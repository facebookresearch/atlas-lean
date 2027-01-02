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

public import MathlibExt.Combinatorics.ErdosProblem1026Defs
import MathlibExt.Combinatorics.ErdosProblem1026UpperBoundOneHolds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Erdős Problem 1026: the optimal constant is one

This module proves
`MathlibExt.Combinatorics.ErdosProblem1026Wanted.optimalConstantOne_holds`: the constant `1` is
the greatest element of
`MathlibExt.Combinatorics.ErdosProblem1026Wanted.admissibleConstants`.

* `1` is admissible. For a sequence `x` of `n ≥ 1` distinct positive reals, let `a i` (resp.
  `b i`) be the largest sum of a monotone (resp. antitone) subsequence ending at `i`. For
  `i < j` the half-open squares `[a i - x i, a i) × [b i - x i, b i)` and
  `[a j - x j, a j) × [b j - x j, b j)` are disjoint, and all of them lie in `[0, A) × [0, B)`,
  where `A` and `B` are the largest values of `a` and `b`. Comparing Lebesgue measures gives
  `∑ i, x i ^ 2 ≤ A * B`, and the Cauchy–Schwarz inequality then gives a monotone subsequence
  sum of at least `(∑ i, x i) / √n`.
* No `c > 1` is admissible, as proved in
  `MathlibExt.Combinatorics.ErdosProblem1026UpperBoundOneHolds.upperBoundOne_holds`.

## References

Erdos Problems #1026, https://www.erdosproblems.com/1026; J. Tidor, V. Wang, B. Yang,
1-color-avoiding paths, special tournaments, and incidence geometry (2016),
https://arxiv.org/abs/1608.04153; formal-conjectures erdos_1026 and variants,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1026.lean.
-/

@[expose] public section

open Filter

namespace MathlibExt.Combinatorics.ErdosProblem1026Wanted

/-- The optimal admissible constant is one (established). -/
def optimalConstantOne : Prop :=
  IsGreatest admissibleConstants 1

section Helpers

/-! ### The lower bound: a large monotone subsequence sum -/

/-- Extending a monotone subsequence ending at `i` by a later, larger term `j`. -/
private lemma extend_monotoneOn {n : ℕ} {x : Fin n → ℝ} {i j : Fin n} {I : Finset (Fin n)}
    (hiI : i ∈ I) (hle : ∀ l ∈ I, l ≤ i) (hm : MonotoneOn x ↑I) (hij : i < j)
    (hx : x i < x j) : MonotoneOn x ↑(insert j I) := by
  rw [Finset.coe_insert, Set.monotoneOn_insert_iff]
  refine ⟨fun b hb _ => ?_, fun b hb hjb => ?_, hm⟩
  · exact (hm hb hiI (hle b hb)).trans hx.le
  · exact absurd (hjb.trans (hle b hb)) (not_le.2 hij)

/-- Extending an antitone subsequence ending at `i` by a later, smaller term `j`. -/
private lemma extend_antitoneOn {n : ℕ} {x : Fin n → ℝ} {i j : Fin n} {I : Finset (Fin n)}
    (hiI : i ∈ I) (hle : ∀ l ∈ I, l ≤ i) (hm : AntitoneOn x ↑I) (hij : i < j)
    (hx : x j < x i) : AntitoneOn x ↑(insert j I) := by
  rw [Finset.coe_insert, Set.antitoneOn_insert_iff]
  refine ⟨fun b hb _ => ?_, fun b hb hjb => ?_, hm⟩
  · exact hx.le.trans (hm hb hiI (hle b hb))
  · exact absurd (hjb.trans (hle b hb)) (not_le.2 hij)

/-- Disjoint half-open squares inside a half-open rectangle: the sum of their areas is at most
the area of the rectangle. -/
private lemma sum_sq_le_of_disjoint {n : ℕ} (x a b : Fin n → ℝ) (A B : ℝ)
    (hpos : ∀ i, 0 < x i) (ha : ∀ i, x i ≤ a i) (hb : ∀ i, x i ≤ b i)
    (hA : ∀ i, a i ≤ A) (hB : ∀ i, b i ≤ B) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hdisj : Pairwise fun i j =>
      Disjoint (Set.Ico (a i - x i) (a i) ×ˢ Set.Ico (b i - x i) (b i))
        (Set.Ico (a j - x j) (a j) ×ˢ Set.Ico (b j - x j) (b j))) :
    ∑ i, x i ^ 2 ≤ A * B := by
  set Q : Fin n → Set (ℝ × ℝ) := fun i =>
    Set.Ico (a i - x i) (a i) ×ˢ Set.Ico (b i - x i) (b i) with hQ
  have hvol : ∀ i, MeasureTheory.volume (Q i) = ENNReal.ofReal (x i ^ 2) := by
    intro i
    rw [hQ, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Ico, Real.volume_Ico, sub_sub_cancel, sub_sub_cancel,
      ← ENNReal.ofReal_mul (hpos i).le, sq]
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin n)), Q i) ⊆ Set.Ico 0 A ×ˢ Set.Ico 0 B := by
    intro p hp
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hp
    obtain ⟨i, hi⟩ := hp
    refine Set.prod_mono (Set.Ico_subset_Ico ?_ (hA i)) (Set.Ico_subset_Ico ?_ (hB i)) hi
    · linarith [ha i]
    · linarith [hb i]
  have hrect : MeasureTheory.volume (Set.Ico 0 A ×ˢ Set.Ico 0 B) =
      ENNReal.ofReal A * ENNReal.ofReal B := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ico,
      Real.volume_Ico, sub_zero, sub_zero]
  have hmeas := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  rw [MeasureTheory.measure_biUnion_finset (fun i _ j _ hij => hdisj hij)
      (fun i _ => measurableSet_Ico.prod measurableSet_Ico), hrect,
    Finset.sum_congr rfl (fun i _ => hvol i)] at hmeas
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (x i)),
    ← ENNReal.ofReal_mul hA0] at hmeas
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA0 hB0)).1 hmeas

/-- Every sequence of distinct positive reals of length `n` has a monotone or antitone
subsequence whose sum `S` satisfies `(∑ i, x i) ^ 2 ≤ n * S ^ 2`. -/
private lemma exists_sum_sq_le {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x)
    (hpos : ∀ i, 0 < x i) :
    ∃ S ∈ monotonicSubsequenceSums x, 0 ≤ S ∧ (∑ i, x i) ^ 2 ≤ n * S ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, ⟨∅, Or.inl (fun a ha => by simp at ha), by simp⟩, le_rfl, by simp⟩
  have hC : ∀ i : Fin n, ∃ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun I : Finset (Fin n) => i ∈ I ∧ (∀ l ∈ I, l ≤ i) ∧ MonotoneOn x ↑I),
      ∀ J ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun I : Finset (Fin n) => i ∈ I ∧ (∀ l ∈ I, l ≤ i) ∧ MonotoneOn x ↑I),
        ∑ l ∈ J, x l ≤ ∑ l ∈ I, x l := fun i =>
    Finset.exists_max_image _ _ ⟨{i}, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Finset.mem_singleton_self _, fun l hl => (Finset.mem_singleton.1 hl).le,
      by rw [Finset.coe_singleton]; exact Set.subsingleton_singleton.monotoneOn x⟩⟩
  have hD : ∀ i : Fin n, ∃ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun I : Finset (Fin n) => i ∈ I ∧ (∀ l ∈ I, l ≤ i) ∧ AntitoneOn x ↑I),
      ∀ J ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun I : Finset (Fin n) => i ∈ I ∧ (∀ l ∈ I, l ≤ i) ∧ AntitoneOn x ↑I),
        ∑ l ∈ J, x l ≤ ∑ l ∈ I, x l := fun i =>
    Finset.exists_max_image _ _ ⟨{i}, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Finset.mem_singleton_self _, fun l hl => (Finset.mem_singleton.1 hl).le,
      by rw [Finset.coe_singleton]; exact Set.subsingleton_singleton.antitoneOn x⟩⟩
  choose I hIC hImax using hC
  choose J hJD hJmax using hD
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hIC hJD hImax hJmax
  set a : Fin n → ℝ := fun i => ∑ l ∈ I i, x l with ha_def
  set b : Fin n → ℝ := fun i => ∑ l ∈ J i, x l with hb_def
  have ha : ∀ i, x i ≤ a i := fun i => by
    simpa using hImax i {i} ⟨Finset.mem_singleton_self _,
      fun l hl => (Finset.mem_singleton.1 hl).le,
      by rw [Finset.coe_singleton]; exact Set.subsingleton_singleton.monotoneOn x⟩
  have hb : ∀ i, x i ≤ b i := fun i => by
    simpa using hJmax i {i} ⟨Finset.mem_singleton_self _,
      fun l hl => (Finset.mem_singleton.1 hl).le,
      by rw [Finset.coe_singleton]; exact Set.subsingleton_singleton.antitoneOn x⟩
  have hinc : ∀ i j, i < j → x i < x j → a i + x j ≤ a j := by
    intro i j hij hxij
    have hjI : j ∉ I i := fun h => absurd ((hIC i).2.1 j h) (not_le.2 hij)
    have := hImax j (insert j (I i)) ⟨Finset.mem_insert_self _ _,
      fun l hl => by
        rcases Finset.mem_insert.1 hl with rfl | hl
        · exact le_rfl
        · exact ((hIC i).2.1 l hl).trans hij.le,
      extend_monotoneOn (hIC i).1 (hIC i).2.1 (hIC i).2.2 hij hxij⟩
    rw [Finset.sum_insert hjI] at this
    change x j + a i ≤ a j at this
    linarith
  have hdec : ∀ i j, i < j → x j < x i → b i + x j ≤ b j := by
    intro i j hij hxij
    have hjJ : j ∉ J i := fun h => absurd ((hJD i).2.1 j h) (not_le.2 hij)
    have := hJmax j (insert j (J i)) ⟨Finset.mem_insert_self _ _,
      fun l hl => by
        rcases Finset.mem_insert.1 hl with rfl | hl
        · exact le_rfl
        · exact ((hJD i).2.1 l hl).trans hij.le,
      extend_antitoneOn (hJD i).1 (hJD i).2.1 (hJD i).2.2 hij hxij⟩
    rw [Finset.sum_insert hjJ] at this
    change x j + b i ≤ b j at this
    linarith
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ a hne
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ b hne
  have hlt : ∀ i j, i < j →
      Disjoint (Set.Ico (a i - x i) (a i) ×ˢ Set.Ico (b i - x i) (b i))
        (Set.Ico (a j - x j) (a j) ×ˢ Set.Ico (b j - x j) (b j)) := by
    intro i j hij
    rw [Set.disjoint_prod]
    rcases lt_or_gt_of_ne (hx.ne hij.ne) with hxij | hxij
    · left
      rw [Set.disjoint_left]
      intro t ht ht'
      linarith [ht.2, ht'.1, hinc i j hij hxij]
    · right
      rw [Set.disjoint_left]
      intro t ht ht'
      linarith [ht.2, ht'.1, hdec i j hij hxij]
  have hdisj : Pairwise fun i j =>
      Disjoint (Set.Ico (a i - x i) (a i) ×ˢ Set.Ico (b i - x i) (b i))
        (Set.Ico (a j - x j) (a j) ×ˢ Set.Ico (b j - x j) (b j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  have hA0 : 0 ≤ a i₀ := (hpos i₀).le.trans (ha i₀)
  have hB0 : 0 ≤ b j₀ := (hpos j₀).le.trans (hb j₀)
  have hsq := sum_sq_le_of_disjoint x a b (a i₀) (b j₀) hpos ha hb
    (fun i => hi₀ i (Finset.mem_univ _)) (fun i => hj₀ i (Finset.mem_univ _)) hA0 hB0 hdisj
  have hCS := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := x)
  rw [Finset.card_univ, Fintype.card_fin] at hCS
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases le_total (a i₀) (b j₀) with hab | hab
  · refine ⟨b j₀, ⟨J j₀, Or.inr (hJD j₀).2.2, rfl⟩, hB0, ?_⟩
    calc (∑ i, x i) ^ 2 ≤ n * ∑ i, x i ^ 2 := hCS
      _ ≤ n * (a i₀ * b j₀) := mul_le_mul_of_nonneg_left hsq hn0
      _ ≤ n * b j₀ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hn0
  · refine ⟨a i₀, ⟨I i₀, Or.inl (hIC i₀).2.2, rfl⟩, hA0, ?_⟩
    calc (∑ i, x i) ^ 2 ≤ n * ∑ i, x i ^ 2 := hCS
      _ ≤ n * (a i₀ * b j₀) := mul_le_mul_of_nonneg_left hsq hn0
      _ ≤ n * a i₀ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hn0

/-- The constant `1` is admissible. -/
private lemma one_mem_admissibleConstants : (1 : ℝ) ∈ admissibleConstants := by
  intro ε hε
  refine Filter.Eventually.of_forall fun n x hx hpos => ?_
  obtain ⟨S, hS, hS0, hsq⟩ := exists_sum_sq_le x hx hpos
  refine ⟨S, hS, ?_⟩
  have hsum : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (hpos i).le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hS0
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hle : ∑ i, x i ≤ Real.sqrt (n : ℝ) * S := by
    have h1 : (Real.sqrt (n : ℝ) * S) ^ 2 = n * S ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (pow_le_pow_iff_left₀ hsum (mul_nonneg hsqrt.le hS0) two_ne_zero).1 (h1 ▸ hsq)
  rw [div_mul_eq_mul_div, div_le_iff₀ hsqrt]
  nlinarith

end Helpers

/--
Resolved true: All five targets hold. weightedErdosSzekeres is the Tidor-Wang-Yang / Wagner
weighted Erdos-Szekeres theorem (k^2 distinct positive reals summing to 1 have a monotone
subsequence of sum >= 1/k). It gives 1 admissible for all n by padding to the next square with
tiny distinct trailing terms (1/ceil(sqrt n) >= (1-eps)/sqrt n eventually); lowerBoundSqrtTwo
follows by downward closure (also Hanani). upperBoundOne: at square n=k^2, k decreasing blocks
of k nearly equal increasing values have every monotone subsequence sum ~1/k, so no c>1 is
admissible. hananiPartition is Hanani's (sqrt2+o(1))sqrt n monotone partition bound. Encoding
matches upstream verbatim. This records external mathematics; no external Lean proof was
replayed or imported by this migration. This target holds: Target optimalConstantOne holds. All
five targets hold. weightedErdosSzekeres is the Tidor-Wang-Yang / Wagner weighted Erdos-Szekeres
theorem (k^2 distinct positive reals summing to 1 have a monotone subsequence of sum >= 1/k). It
gives 1 admissible for all n by padding to the next square with tiny distinct trailing terms
(1/ceil(sqrt n) >= (1-eps)/sqrt n eventually); lowerBoundSqrtTwo follows by downward closure
(also Hanani). upperBoundOne: at square n=k^2, k decreasing blocks of k nearly equal increasing
values have every monotone subsequence sum ~1/k, so no c>1 is admissible. hananiPartition is
Hanani's (sqrt2+o(1))sqrt n monotone partition bound. Encoding matches upstream verbatim.
Source: Erdos Problems #1026, https://www.erdosproblems.com/1026; J. Tidor, V. Wang, B. Yang,
1-color-avoiding paths, special tournaments, and incidence geometry (2016),
https://arxiv.org/abs/1608.04153; formal-conjectures erdos_1026 and variants,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1026.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1026`.
-/
public theorem optimalConstantOne_holds : optimalConstantOne :=
  ⟨one_mem_admissibleConstants, upperBoundOne_holds⟩

end MathlibExt.Combinatorics.ErdosProblem1026Wanted
