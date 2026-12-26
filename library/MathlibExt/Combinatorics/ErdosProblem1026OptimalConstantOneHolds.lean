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
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Monotone.Basic
public import MathlibExt.Combinatorics.Order.WeightedErdosSzekeres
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
* No `c > 1` is admissible. For `n = k * k` and a large offset `M`, the sequence made of `k`
  decreasing blocks of `k` increasing values near `M` has every monotone subsequence of length at
  most `k`, so every monotone subsequence sum is at most `k * (M + k)`.

## References

Erdos Problems #1026, https://www.erdosproblems.com/1026; J. Tidor, V. Wang, B. Yang,
1-color-avoiding paths, special tournaments, and incidence geometry (2016),
https://arxiv.org/abs/1608.04153; formal-conjectures erdos_1026 and variants,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1026.lean.
-/

@[expose] public section

open Filter

namespace MathlibExt.Combinatorics.ErdosProblem1026Wanted

/-- The set of admissible constants `c`. -/
def admissibleConstants : Set ℝ :=
  {c : ℝ | ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ,
    Function.Injective x → (∀ i, 0 < x i) →
    ∃ S ∈ monotonicSubsequenceSums x,
      (c - ε) / Real.sqrt (n : ℝ) * (∑ i, x i) ≤ S}

/-- The optimal admissible constant is one (established). -/
def optimalConstantOne : Prop :=
  IsGreatest admissibleConstants 1

/-- One is an upper bound on the admissible constants (established). -/
def upperBoundOne : Prop :=
  1 ∈ upperBounds admissibleConstants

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

/-! ### The upper bound: decreasing blocks of increasing values -/

/-- The block sequence on `Fin (k * k)`: block `q = i / k` and position `r = i % k` give the
value `M + r - k * q`. -/
private noncomputable def blockSeq (k : ℕ) (M : ℝ) (i : Fin (k * k)) : ℝ :=
  M + (((i : ℕ) % k : ℕ) : ℝ) - k * (((i : ℕ) / k : ℕ) : ℝ)

/-- Comparing two positions: a later block is smaller; inside a block the values increase. -/
private lemma blockSeq_cmp {k : ℕ} (M : ℝ) {i j : Fin (k * k)} (hij : i < j) :
    ((i : ℕ) / k < (j : ℕ) / k ∧ blockSeq k M j < blockSeq k M i) ∨
      ((i : ℕ) / k = (j : ℕ) / k ∧ blockSeq k M i < blockSeq k M j) := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by
    subst h
    exact absurd j.isLt (by simp)
  have hij' : (i : ℕ) < j := hij
  rcases (Nat.div_le_div_right (c := k) hij'.le).lt_or_eq with h | h
  · left
    refine ⟨h, ?_⟩
    have hr : (((j : ℕ) % k : ℕ) : ℝ) + 1 ≤ k := by
      exact_mod_cast Nat.mod_lt _ hk
    have hq : (((i : ℕ) / k : ℕ) : ℝ) + 1 ≤ (((j : ℕ) / k : ℕ) : ℝ) := by
      exact_mod_cast h
    have hr0 : (0 : ℝ) ≤ (((i : ℕ) % k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    unfold blockSeq
    nlinarith
  · right
    refine ⟨h, ?_⟩
    have h1 := Nat.div_add_mod (i : ℕ) k
    have h2 := Nat.div_add_mod (j : ℕ) k
    rw [h] at h1
    have hr : (i : ℕ) % k < (j : ℕ) % k := by
      generalize k * ((j : ℕ) / k) = t at h1 h2
      omega
    have hr' : (((i : ℕ) % k : ℕ) : ℝ) < (((j : ℕ) % k : ℕ) : ℝ) := by exact_mod_cast hr
    unfold blockSeq
    rw [h]
    linarith

/-- The block sequence is injective. -/
private lemma blockSeq_injective (k : ℕ) (M : ℝ) : Function.Injective (blockSeq k M) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · rcases blockSeq_cmp M h with ⟨-, h'⟩ | ⟨-, h'⟩ <;> linarith
  · rcases blockSeq_cmp M h with ⟨-, h'⟩ | ⟨-, h'⟩ <;> linarith

/-- Every value of the block sequence lies in `[M - k * k, M + k]`. -/
private lemma blockSeq_bounds {k : ℕ} (M : ℝ) (i : Fin (k * k)) :
    M - k * k ≤ blockSeq k M i ∧ blockSeq k M i ≤ M + k := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by
    subst h
    exact absurd i.isLt (by simp)
  have hr : (((i : ℕ) % k : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.mod_lt _ hk).le
  have hq : (((i : ℕ) / k : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.div_lt_of_lt_mul i.isLt).le
  have hr0 : (0 : ℝ) ≤ (((i : ℕ) % k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ (((i : ℕ) / k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold blockSeq
  constructor <;> nlinarith

/-- A monotone or antitone subsequence of the block sequence has at most `k` terms. -/
private lemma card_le_of_monotoneOn_or_antitoneOn {k : ℕ} (M : ℝ) {I : Finset (Fin (k * k))}
    (h : MonotoneOn (blockSeq k M) ↑I ∨ AntitoneOn (blockSeq k M) ↑I) : I.card ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun i =>
      absurd i.isLt (by simp))).le
  rcases h with h | h
  · have hsame : ∀ i ∈ I, ∀ j ∈ I, i < j → (i : ℕ) / k = (j : ℕ) / k := by
      intro i hi j hj hij
      rcases blockSeq_cmp M hij with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact absurd (h hi hj hij.le) (not_le.2 h2)
      · exact h1
    have hinj : Set.InjOn (fun i : Fin (k * k) => (i : ℕ) % k) ↑I := by
      intro i hi j hj hij
      have h4 : (i : ℕ) % k = (j : ℕ) % k := hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h3 := hsame i hi j hj hlt
        have : (i : ℕ) = j := by
          rw [← Nat.div_add_mod (i : ℕ) k, ← Nat.div_add_mod (j : ℕ) k, h3, h4]
        exact hne (Fin.ext this)
      · have h3 := hsame j hj i hi hlt
        have : (i : ℕ) = j := by
          rw [← Nat.div_add_mod (i : ℕ) k, ← Nat.div_add_mod (j : ℕ) k, h3, h4]
        exact hne (Fin.ext this)
    calc I.card ≤ (Finset.range k).card :=
          Finset.card_le_card_of_injOn _
            (fun i _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hk))) hinj
      _ = k := Finset.card_range k
  · have hinj : Set.InjOn (fun i : Fin (k * k) => (i : ℕ) / k) ↑I := by
      intro i hi j hj hij
      have h4 : (i : ℕ) / k = (j : ℕ) / k := hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rcases blockSeq_cmp M hlt with ⟨h1, -⟩ | ⟨-, h2⟩
        · omega
        · exact absurd (h hi hj hlt.le) (not_le.2 h2)
      · rcases blockSeq_cmp M hlt with ⟨h1, -⟩ | ⟨-, h2⟩
        · omega
        · exact absurd (h hj hi hlt.le) (not_le.2 h2)
    calc I.card ≤ (Finset.range k).card :=
          Finset.card_le_card_of_injOn _
            (fun i _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.div_lt_of_lt_mul i.isLt)))
            hinj
      _ = k := Finset.card_range k

/-- Every admissible constant is at most `1`. -/
private lemma le_one_of_mem_admissibleConstants {c : ℝ} (hc : c ∈ admissibleConstants) :
    c ≤ 1 := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc ((c - 1) / 2) (by linarith))
  set k : ℕ := N + 1 with hk_def
  have hk1 : (1 : ℝ) ≤ k := by
    rw [hk_def]
    push_cast
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  set d : ℝ := c - (c - 1) / 2 with hd
  have hd1 : 0 < d - 1 := by rw [hd]; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((k + d * (k * k)) / (d - 1))
  rw [div_lt_iff₀ hd1] at hm
  set M : ℝ := m + k * k + 1 with hM
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hkey : k + d * (k * k) < (d - 1) * M := by
    rw [hM]
    nlinarith
  have hNk : N ≤ k * k := by
    rw [hk_def]
    nlinarith
  obtain ⟨S, ⟨I, hI, rfl⟩, hS⟩ := hN (k * k) hNk (blockSeq k M) (blockSeq_injective k M)
    (fun i => by linarith [(blockSeq_bounds M i).1])
  have hsqrt : Real.sqrt ((k * k : ℕ) : ℝ) = k := by
    push_cast
    exact Real.sqrt_mul_self (Nat.cast_nonneg k)
  rw [hsqrt] at hS
  have hup : ∑ i ∈ I, blockSeq k M i ≤ k * (M + k) := by
    calc ∑ i ∈ I, blockSeq k M i ≤ I.card • (M + k) :=
          Finset.sum_le_card_nsmul _ _ _ fun i _ => (blockSeq_bounds M i).2
      _ = (I.card : ℝ) * (M + k) := nsmul_eq_mul _ _
      _ ≤ k * (M + k) := by
          apply mul_le_mul_of_nonneg_right _ (by rw [hM]; positivity)
          exact_mod_cast card_le_of_monotoneOn_or_antitoneOn M hI
  have hlow : (k * k : ℝ) * (M - k * k) ≤ ∑ i, blockSeq k M i := by
    calc (k * k : ℝ) * (M - k * k) = (Finset.univ : Finset (Fin (k * k))).card • (M - k * k) := by
          rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ∑ i, blockSeq k M i :=
          Finset.card_nsmul_le_sum _ _ _ fun i _ => (blockSeq_bounds M i).1
  have hkpos : (0 : ℝ) < k := by linarith
  have h1 : d * k * (M - k * k) ≤ d / k * ∑ i, blockSeq k M i := by
    calc d * k * (M - k * k) = d / k * ((k * k : ℝ) * (M - k * k)) := by
          field_simp
      _ ≤ d / k * ∑ i, blockSeq k M i :=
          mul_le_mul_of_nonneg_left hlow (div_nonneg (by linarith) hkpos.le)
  have h2 : d * (M - k * k) ≤ M + k := by
    have := h1.trans (hS.trans hup)
    nlinarith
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
  ⟨one_mem_admissibleConstants, fun _ hc => le_one_of_mem_admissibleConstants hc⟩

/--
Resolved true: All five targets hold. weightedErdosSzekeres is the Tidor-Wang-Yang / Wagner
weighted Erdos-Szekeres theorem (k^2 distinct positive reals summing to 1 have a monotone
subsequence of sum >= 1/k). It gives 1 admissible for all n by padding to the next square with
tiny distinct trailing terms (1/ceil(sqrt n) >= (1-eps)/sqrt n eventually); lowerBoundSqrtTwo
follows by downward closure (also Hanani). upperBoundOne: at square n=k^2, k decreasing blocks
of k nearly equal increasing values have every monotone subsequence sum ~1/k, so no c>1 is
admissible. hananiPartition is Hanani's (sqrt2+o(1))sqrt n monotone partition bound. Encoding
matches upstream verbatim. This records external mathematics; no external Lean proof was
replayed or imported by this migration. This target holds: Target upperBoundOne holds. All five
targets hold. weightedErdosSzekeres is the Tidor-Wang-Yang / Wagner weighted Erdos-Szekeres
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
public theorem upperBoundOne_holds : upperBoundOne :=
  optimalConstantOne_holds.2

end MathlibExt.Combinatorics.ErdosProblem1026Wanted
