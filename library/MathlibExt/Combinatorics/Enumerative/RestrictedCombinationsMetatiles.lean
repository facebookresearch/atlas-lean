/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Composition
public import MathlibExt.Combinatorics.Enumerative.RestrictedCombinations

/-!
# Combinations without specified separations: metatiles and compositions

Statements from Michael A. Allen, *Connections Between Combinations Without Specified
Separations and Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of
Integer Sequences 28 (2025), Article 25.3.7 (arXiv:2409.00624v4).

`restrictedCombinationCount Q n k` is the paper's `S^Q_{n,k}`: the number of `k`-subsets of
`{1, …, n}` in which no two elements differ by an element of `Q`; `restrictedCombinationTotal Q n`
is `S^Q_n`.

The main result, `restrictedCombinationTotal_eq_card_compositions_iff_metatiles`, is Lemma 15,
formalized here with the finite set of parts in condition (i) assumed to contain `1`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Restricted combinations with no forbidden differences.** For all natural numbers $n$ and
$k$, the number $S^{\emptyset}_{n,k}$ of $k$-subsets of $\{1, \dots, n\}$ in which no two
elements differ by an element of the empty set is the binomial coefficient $\binom{n}{k}$.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Section 1. -/
public theorem restrictedCombinationCount_empty (n k : ℕ) :
    restrictedCombinationCount ∅ n k = n.choose k := by
  unfold restrictedCombinationCount restrictedCombinations
  rw [Finset.filter_true_of_mem (fun s _ => by simp), Finset.card_powersetCard, Nat.card_Icc,
    Nat.add_sub_cancel]

/-- **Subsets of $\{1, 2, 3, 4\}$ with no two consecutive elements.** There are exactly $8$
subsets of $\{1, 2, 3, 4\}$ in which no two elements differ by $1$.

This is the case $n = 4$ of the identity $S^{\{1\}}_n = F_{n+2}$, where $S^{\{1\}}_n$ is the
number of subsets of $\{1, \dots, n\}$ in which no two elements differ by $1$ and $F_m$ is the
$m$-th Fibonacci number ($F_1 = F_2 = 1$): $F_6 = 8$.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Section 1 (`S^{1}_n = F_{n+2}`). -/
public theorem restrictedCombinationTotal_singleton_one_four :
    restrictedCombinationTotal {1} 4 = 8 := by
  decide

/-- **Two dominoes on a 4-board.** For $Q = \{1\}$ the $Q$-comb is a domino, and the number
$B^{\{1\}}_{4,2}$ of restricted-overlap tilings of a $4$-board with squares and two $Q$-combs is
$1$.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Section 1. -/
public theorem restrictedOverlapTilingCount_singleton_one_four_two :
    restrictedOverlapTilingCount {1} 4 2 = 1 := by
  decide

/-- **Two interlocking $\{2\}$-combs on a 4-board.** For $Q = \{2\}$, there is exactly one
restricted-overlap tiling of a $4$-board with squares and two $Q$-combs.

Here the $Q$-comb has length $3$, with teeth in cells $0$ and $2$ and a gap in cell $1$; in
the unique tiling the two combs start in cells $0$ and $1$ and interlock.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Section 1. -/
public theorem restrictedOverlapTilingCount_singleton_two_four_two :
    restrictedOverlapTilingCount {2} 4 2 = 1 := by
  decide

/-- **Metatiles with at most two combs.** Let $Q$ be a finite set of natural numbers and $q$ its
largest element ($q = 0$ for $Q = \emptyset$). The set $Q$ has metatiles with at most two combs
if for all natural numbers $N$ and $k$ and every restricted-overlap tiling of an $N$-board with
squares and $k$ $Q$-combs, with set $P$ of comb start cells, any three combs $a < b < c$ in $P$
are separated by a boundary: there is a natural number $j$ with $a < j \le c$ such that no comb
$s \in P$ satisfies $s < j \le s + q$.

A metatile is a gapless grouping of tiles that cannot be split into smaller gapless groupings.
The boundary before cell $j$ separates two metatiles exactly when no tile straddles it, that is,
when no comb $s \in P$ has $s < j \le s + q$ (squares never straddle a boundary). So the
condition says that every metatile of every such tiling contains at most two combs.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Section 1 (metatiles) and Lemma 15. -/
public def MetatilesHaveAtMostTwoCombs (Q : Finset ℕ) : Prop :=
  ∀ N k, ∀ P ∈ restrictedOverlapTilings Q N k, ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a < b → b < c →
    ∃ j, a < j ∧ j ≤ c ∧ ∀ s ∈ P, ¬ (s < j ∧ j ≤ s + Q.sup id)

/-- **For $Q = \emptyset$, metatiles have at most two combs.** For $Q = \emptyset$, every metatile
of every restricted-overlap tiling with squares and $Q$-combs contains at most two combs.

Here the $Q$-comb is a single cell, so no tile straddles a cell boundary and every metatile is a
single tile.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Section 1. -/
public theorem metatilesHaveAtMostTwoCombs_empty : MetatilesHaveAtMostTwoCombs ∅ := by
  intro N k P _ a _ b _ c _ hab hbc
  exact ⟨c, by omega, le_rfl, fun s _ h => by simp at h; omega⟩

/-- **For $Q = \{3\}$, a metatile can contain three combs.** For $Q = \{3\}$ it is not true that
every metatile of every restricted-overlap tiling with squares and $Q$-combs contains at most
two combs.

Here the $Q$-comb is a $(1,2,1)$-comb, and combs starting at cells $0, 1, 2$ of a $6$-board form
a single metatile with three combs.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Section 1. -/
public theorem not_metatilesHaveAtMostTwoCombs_three : ¬ MetatilesHaveAtMostTwoCombs {3} := by
  intro h
  obtain ⟨j, hj0, hj2, hj⟩ := h 6 3 {0, 1, 2} (by decide) 0 (by simp) 1 (by simp) 2 (by simp)
    (by omega) (by omega)
  exact hj 0 (by simp) ⟨hj0, by simp; omega⟩

end

namespace CombTiling

-- The number of compositions of `N` with all parts in `A`.
private noncomputable abbrev compCount (A : Finset ℕ) (N : ℕ) : ℕ :=
  Nat.card {c : Composition N // ∀ b ∈ c.blocks, b ∈ A}

private theorem compCount_eq_card (A : Finset ℕ) (N : ℕ) :
    compCount A N = ((Finset.univ : Finset (Composition N)).filter
      fun c => ∀ b ∈ c.blocks, b ∈ A).card := by
  exact Nat.card_eq_fintype_card.trans (Fintype.card_subtype _)

private theorem compCount_zero (A : Finset ℕ) : compCount A 0 = 1 := by
  rw [compCount_eq_card, Finset.card_eq_one]
  refine ⟨Composition.ones 0, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have hc : c = Composition.ones 0 :=
    Composition.ext (by rw [c.blocks_eq_nil.mpr rfl, (Composition.ones 0).blocks_eq_nil.mpr rfl])
  simp [hc]

private theorem tail_sum {N j : ℕ} (c : Composition N) (hj : 0 < j) (h : c.blocks.headI = j) :
    c.blocks.tail.sum = N - j := by
  have hs := c.blocks_sum
  cases hb : c.blocks with
  | nil => rw [hb] at h; simp at h; omega
  | cons b l =>
    rw [hb] at h hs
    simp only [List.headI_cons] at h
    simp only [List.sum_cons] at hs
    simp only [List.tail_cons]
    omega

-- Sort the compositions of `N` by their first part.
private theorem compCount_rec (A : Finset ℕ) {N : ℕ} (hN : 0 < N) :
    compCount A N =
      ∑ j ∈ Finset.Ioc 0 N, (if j ∈ A then 1 else 0) * compCount A (N - j) := by
  classical
  have H : ∀ c ∈ (Finset.univ : Finset (Composition N)).filter
      (fun c => ∀ b ∈ c.blocks, b ∈ A), c.blocks.headI ∈ Finset.Ioc 0 N := by
    intro c _
    have hs := c.blocks_sum
    cases hb : c.blocks with
    | nil => rw [hb] at hs; simp at hs; omega
    | cons b l =>
      have hpos := c.blocks_pos (show b ∈ c.blocks by simp [hb])
      rw [hb, List.sum_cons] at hs
      simp only [List.headI_cons, Finset.mem_Ioc]
      omega
  rw [compCount_eq_card, Finset.card_eq_sum_card_fiberwise H]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hj0, hjN⟩ := Finset.mem_Ioc.mp hj
  split_ifs with hjA
  · rw [one_mul, compCount_eq_card]
    refine Finset.card_bij'
      (fun c hc => (⟨c.blocks.tail, fun h => c.blocks_pos (List.mem_of_mem_tail h),
        tail_sum c hj0 (Finset.mem_filter.mp hc).2⟩ : Composition (N - j)))
      (fun c _ => (⟨j :: c.blocks, fun h => by
          rcases List.mem_cons.mp h with rfl | h
          · exact hj0
          · exact c.blocks_pos h,
        by rw [List.sum_cons, c.blocks_sum]; omega⟩ : Composition N)) ?_ ?_ ?_ ?_
    · intro c hc
      obtain ⟨hc1, -⟩ := Finset.mem_filter.mp hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 ⊢
      exact fun b hb => hc1 b (List.mem_of_mem_tail hb)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨fun b hb => ?_, rfl⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hjA
      · exact hc b hb
    · intro c hc
      obtain ⟨-, hhead⟩ := Finset.mem_filter.mp hc
      apply Composition.ext
      change j :: c.blocks.tail = c.blocks
      have hs := c.blocks_sum
      obtain ⟨b, l, hb⟩ : ∃ b l, c.blocks = b :: l := by
        cases h : c.blocks with
        | nil => rw [h] at hhead hs; simp at hhead hs; omega
        | cons b l => exact ⟨b, l, rfl⟩
      rw [hb] at hhead ⊢
      simp only [List.headI_cons] at hhead
      simp [hhead]
    · intro c _
      rfl
  · rw [zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hc hhead
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hs := c.blocks_sum
    cases hb : c.blocks with
    | nil => rw [hb] at hhead; simp at hhead; omega
    | cons b l =>
      rw [hb] at hhead
      simp only [List.headI_cons] at hhead
      exact hjA (hhead ▸ hc b (by simp [hb]))

private theorem compCount_mono (A : Finset ℕ) (h1 : 1 ∈ A) : Monotone (compCount A) := by
  refine monotone_nat_of_le_succ fun N => ?_
  rw [compCount_rec A (Nat.succ_pos N)]
  have h := Finset.single_le_sum
    (f := fun j => (if j ∈ A then 1 else 0) * compCount A (N + 1 - j))
    (fun _ _ => Nat.zero_le _)
    (Finset.mem_Ioc.mpr ⟨Nat.one_pos, by omega⟩ : 1 ∈ Finset.Ioc 0 (N + 1))
  simpa [h1] using h

-- All restricted-overlap tilings of an `N`-board, of any number of combs.
private def tilings (Q : Finset ℕ) (N : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range N).filter fun s => s + Q.sup id < N).powerset.filter
    fun P => ∀ s ∈ P, ∀ s' ∈ P, ∀ j ∈ Q, j ≠ 0 → s ≠ s' + j

private theorem mem_tilings {Q P : Finset ℕ} {N : ℕ} :
    P ∈ tilings Q N ↔ (∀ s ∈ P, s + Q.sup id < N) ∧
      ∀ s ∈ P, ∀ s' ∈ P, ∀ j ∈ Q, j ≠ 0 → s ≠ s' + j := by
  simp only [tilings, Finset.mem_filter, Finset.mem_powerset]
  refine and_congr_left' ⟨fun h s hs => (Finset.mem_filter.mp (h hs)).2, fun h s hs =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := h s hs; omega), h s hs⟩⟩

private theorem mem_restrictedOverlapTilings_of_mem {Q P : Finset ℕ} {N : ℕ}
    (hP : P ∈ tilings Q N) : P ∈ restrictedOverlapTilings Q N P.card := by
  simp only [tilings, Finset.mem_filter, Finset.mem_powerset] at hP
  simp only [restrictedOverlapTilings, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨⟨hP.1, by simp⟩, hP.2⟩

private theorem card_tilings (Q : Finset ℕ) (N : ℕ) :
    (tilings Q N).card = ∑ k ∈ Finset.range (N + 1), restrictedOverlapTilingCount Q N k := by
  have H : ∀ P ∈ tilings Q N, P.card ∈ Finset.range (N + 1) := by
    intro P hP
    simp only [tilings, Finset.mem_filter, Finset.mem_powerset] at hP
    have h1 := Finset.card_le_card hP.1
    have h2 : ((Finset.range N).filter fun s => s + Q.sup id < N).card ≤ N :=
      (Finset.card_filter_le _ _).trans (Finset.card_range N).le
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise H]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold restrictedOverlapTilingCount restrictedOverlapTilings
  congr 1
  ext P
  simp only [tilings, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  tauto

private theorem total_eq_card_tilings (Q : Finset ℕ) (n : ℕ) :
    restrictedCombinationTotal Q n = (tilings Q (n + Q.sup id)).card := by
  rw [card_tilings]
  exact (restrictedCombinationCount_eq_restrictedOverlapTilingCount Q n 0).2

private theorem tilings_eq_singleton {Q : Finset ℕ} {N : ℕ} (hN : N ≤ Q.sup id) :
    tilings Q N = {∅} := by
  ext P
  rw [mem_tilings, Finset.mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    exact Finset.eq_empty_of_forall_notMem fun s hs => by have := h s hs; omega
  · rintro rfl
    simp

-- Tilings of an `N`-board with no unstraddled boundary strictly inside the board.
open Classical in
private noncomputable def metatiles (Q : Finset ℕ) (N : ℕ) : Finset (Finset ℕ) :=
  (tilings Q N).filter fun P => ∀ i ∈ Finset.Ioo 0 N, ∃ s ∈ P, s < i ∧ i ≤ s + Q.sup id

private theorem mem_metatiles {Q P : Finset ℕ} {N : ℕ} :
    P ∈ metatiles Q N ↔
      P ∈ tilings Q N ∧ ∀ i, 0 < i → i < N → ∃ s ∈ P, s < i ∧ i ≤ s + Q.sup id := by
  simp only [metatiles, Finset.mem_filter, Finset.mem_Ioo, and_imp]

private theorem exists_cut (q : ℕ) (P : Finset ℕ) :
    ∃ i, 0 < i ∧ ∀ s ∈ P, ¬ (s < i ∧ i ≤ s + q) :=
  ⟨P.sup id + q + 1, by omega, fun s hs h => by
    have : s ≤ P.sup id := Finset.le_sup (f := id) hs
    omega⟩

-- The first boundary that no comb straddles.
private def firstCut (q : ℕ) (P : Finset ℕ) : ℕ :=
  Nat.find (exists_cut q P)

private theorem firstCut_def (q : ℕ) (P : Finset ℕ) :
    firstCut q P = Nat.find (exists_cut q P) := rfl

private theorem firstCut_pos (q : ℕ) (P : Finset ℕ) : 0 < firstCut q P := by
  rw [firstCut_def]
  exact (Nat.find_spec (exists_cut q P)).1

private theorem firstCut_free (q : ℕ) (P : Finset ℕ) :
    ∀ s ∈ P, ¬ (s < firstCut q P ∧ firstCut q P ≤ s + q) := by
  rw [firstCut_def]
  exact (Nat.find_spec (exists_cut q P)).2

private theorem straddled_of_lt_firstCut {q : ℕ} {P : Finset ℕ} {i : ℕ} (hi : 0 < i)
    (h : i < firstCut q P) : ∃ s ∈ P, s < i ∧ i ≤ s + q := by
  rw [firstCut_def] at h
  have := Nat.find_min (exists_cut q P) h
  push Not at this
  exact this hi

private theorem firstCut_eq {q : ℕ} {P : Finset ℕ} {j : ℕ} (hj : 0 < j)
    (hlt : ∀ i, 0 < i → i < j → ∃ s ∈ P, s < i ∧ i ≤ s + q)
    (hfree : ∀ s ∈ P, ¬ (s < j ∧ j ≤ s + q)) : firstCut q P = j := by
  have h1 : firstCut q P ≤ j := by
    rw [firstCut_def]
    exact Nat.find_min' _ ⟨hj, hfree⟩
  have h2 : ¬ firstCut q P < j := fun hcon => by
    obtain ⟨s, hs, h⟩ := hlt _ (firstCut_pos q P) hcon
    exact firstCut_free q P s hs h
  omega

private theorem firstCut_le {Q P : Finset ℕ} {N : ℕ} (hP : P ∈ tilings Q N) (hN : 0 < N) :
    firstCut (Q.sup id) P ≤ N := by
  rw [firstCut_def]
  exact Nat.find_min' _ ⟨hN, fun s hs h => by have := (mem_tilings.mp hP).1 s hs; omega⟩

-- Sort the tilings of an `N`-board by the length of their first metatile.
private theorem card_tilings_rec (Q : Finset ℕ) {N : ℕ} (hN : 0 < N) :
    (tilings Q N).card =
      ∑ j ∈ Finset.Ioc 0 N, (metatiles Q j).card * (tilings Q (N - j)).card := by
  classical
  have H : ∀ P ∈ tilings Q N, firstCut (Q.sup id) P ∈ Finset.Ioc 0 N := fun P hP =>
    Finset.mem_Ioc.mpr ⟨firstCut_pos _ _, firstCut_le hP hN⟩
  rw [Finset.card_eq_sum_card_fiberwise H]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hj0, hjN⟩ := Finset.mem_Ioc.mp hj
  have hq : ∀ d ∈ Q, d ≤ Q.sup id := fun d hd => Finset.le_sup (f := id) hd
  rw [← Finset.card_product]
  refine Finset.card_bij' (fun P _ => (P.filter (· < j), (P.filter (j ≤ ·)).image (· - j)))
    (fun x _ => x.1 ∪ x.2.image (· + j)) ?_ ?_ ?_ ?_
  · intro P hP
    obtain ⟨hPt, hcut⟩ := Finset.mem_filter.mp hP
    obtain ⟨hfit, hsep⟩ := mem_tilings.mp hPt
    rw [Finset.mem_product]
    refine ⟨mem_metatiles.mpr ⟨mem_tilings.mpr ⟨?_, ?_⟩, ?_⟩, mem_tilings.mpr ⟨?_, ?_⟩⟩
    · intro s hs
      obtain ⟨hsP, hsj⟩ := Finset.mem_filter.mp hs
      have := firstCut_free (Q.sup id) P s hsP
      rw [hcut] at this
      omega
    · intro s hs s' hs' d hd hd0
      exact hsep s (Finset.mem_filter.mp hs).1 s' (Finset.mem_filter.mp hs').1 d hd hd0
    · intro i hi hij
      obtain ⟨s, hs, h⟩ := straddled_of_lt_firstCut hi (hcut ▸ hij)
      exact ⟨s, Finset.mem_filter.mpr ⟨hs, by omega⟩, h⟩
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hsP, hjs⟩ := Finset.mem_filter.mp hs
      have := hfit s hsP
      omega
    · intro t ht t' ht' d hd hd0 he
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp ht'
      obtain ⟨hsP, hjs⟩ := Finset.mem_filter.mp hs
      obtain ⟨hsP', hjs'⟩ := Finset.mem_filter.mp hs'
      exact hsep s hsP s' hsP' d hd hd0 (by omega)
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
    obtain ⟨h1t, hind⟩ := mem_metatiles.mp h1
    obtain ⟨hfit1, hsep1⟩ := mem_tilings.mp h1t
    obtain ⟨hfit2, hsep2⟩ := mem_tilings.mp h2
    have hmem : ∀ s, s ∈ x.1 ∪ x.2.image (· + j) ↔ s ∈ x.1 ∨ ∃ t ∈ x.2, t + j = s := by
      intro s
      simp
    refine Finset.mem_filter.mpr ⟨mem_tilings.mpr ⟨?_, ?_⟩, ?_⟩
    · intro s hs
      rcases (hmem s).mp hs with hs | ⟨t, ht, rfl⟩
      · have := hfit1 s hs
        omega
      · have := hfit2 t ht
        omega
    · intro s hs s' hs' d hd hd0 he
      have := hq d hd
      rcases (hmem s).mp hs with hs | ⟨t, ht, rfl⟩ <;>
        rcases (hmem s').mp hs' with hs' | ⟨t', ht', rfl⟩
      · exact hsep1 s hs s' hs' d hd hd0 he
      · have := hfit1 s hs
        omega
      · have := hfit1 s' hs'
        omega
      · exact hsep2 t ht t' ht' d hd hd0 (by omega)
    · apply firstCut_eq hj0
      · intro i hi hij
        obtain ⟨s, hs, h⟩ := hind i hi hij
        exact ⟨s, Finset.mem_union_left _ hs, h⟩
      · intro s hs h
        rcases (hmem s).mp hs with hs | ⟨t, ht, rfl⟩
        · have := hfit1 s hs
          omega
        · omega
  · intro P hP
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro (⟨hs, -⟩ | ⟨t, ⟨u, ⟨hu, hju⟩, rfl⟩, rfl⟩)
      · exact hs
      · rwa [Nat.sub_add_cancel hju]
    · intro hs
      by_cases hsj : s < j
      · exact Or.inl ⟨hs, hsj⟩
      · exact Or.inr ⟨s - j, ⟨s, ⟨hs, by omega⟩, rfl⟩, by omega⟩
  · intro x hx
    obtain ⟨h1, -⟩ := Finset.mem_product.mp hx
    have hfit1 := (mem_tilings.mp (mem_metatiles.mp h1).1).1
    refine Prod.ext ?_ ?_
    · ext s
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hs | ⟨t, -, rfl⟩, hsj⟩
        · exact hs
        · omega
      · intro hs
        exact ⟨Or.inl hs, by have := hfit1 s hs; omega⟩
    · ext t
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨s, ⟨hs | ⟨u, hu, rfl⟩, hjs⟩, rfl⟩
        · have := hfit1 s hs
          omega
        · rwa [Nat.add_sub_cancel]
      · intro ht
        exact ⟨t + j, ⟨Or.inr ⟨t, ht, rfl⟩, by omega⟩, by omega⟩

private theorem card_tilings_zero (Q : Finset ℕ) : (tilings Q 0).card = 1 := by
  rw [tilings_eq_singleton (Nat.zero_le _), Finset.card_singleton]

-- The coefficients of such a recurrence determine the sequence, and conversely.
private theorem eq_of_rec {G c m a : ℕ → ℕ} (hG0 : G 0 = c 0)
    (hG : ∀ N, 0 < N → G N = ∑ j ∈ Finset.Ioc 0 N, m j * G (N - j))
    (hc : ∀ N, 0 < N → c N = ∑ j ∈ Finset.Ioc 0 N, a j * c (N - j))
    (hma : ∀ j, 0 < j → m j = a j) (N : ℕ) : G N = c N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact hG0
    · rw [hG N hN, hc N hN]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hj0, hjN⟩ := Finset.mem_Ioc.mp hj
      rw [hma j hj0, ih (N - j) (by omega)]

private theorem coeff_eq_of_rec {G m a : ℕ → ℕ} (hG0 : G 0 = 1)
    (hm : ∀ N, 0 < N → G N = ∑ j ∈ Finset.Ioc 0 N, m j * G (N - j))
    (ha : ∀ N, 0 < N → G N = ∑ j ∈ Finset.Ioc 0 N, a j * G (N - j)) (j : ℕ) (hj : 0 < j) :
    m j = a j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h := (hm (k + 1) hj).symm.trans (ha (k + 1) hj)
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le k), Finset.sum_Ioc_succ_top (Nat.zero_le k),
      Nat.sub_self, hG0, mul_one, mul_one] at h
    have hs : ∑ i ∈ Finset.Ioc 0 k, m i * G (k + 1 - i) =
        ∑ i ∈ Finset.Ioc 0 k, a i * G (k + 1 - i) :=
      Finset.sum_congr rfl fun i hi => by
        obtain ⟨hi0, hik⟩ := Finset.mem_Ioc.mp hi
        rw [ih i (by omega) hi0]
    omega

-- The parts `1`, `q + 1` and `q + 1 + p` for `p ∈ {1, …, q} \ Q`.
private def explicitParts (Q : Finset ℕ) : Finset ℕ :=
  {1, Q.sup id + 1} ∪ (Finset.Icc 1 (Q.sup id) \ Q).image fun p => Q.sup id + 1 + p

private theorem mem_explicitParts {Q : Finset ℕ} {b : ℕ} :
    b ∈ explicitParts Q ↔
      b = 1 ∨ b = Q.sup id + 1 ∨ ∃ p ∈ Finset.Icc 1 (Q.sup id) \ Q, b = Q.sup id + 1 + p := by
  simp only [explicitParts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image]
  constructor
  · rintro ((h | h) | ⟨p, hp, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
  · rintro (h | h | ⟨p, hp, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨p, hp, rfl⟩

-- The only possible metatile of length `j` when metatiles have at most two combs.
private def canonicalMetatile (q j : ℕ) : Finset ℕ :=
  if j = 1 then ∅ else if j = q + 1 then {0} else {0, j - (q + 1)}

private theorem canonicalMetatile_mem_iff {Q : Finset ℕ} (hq : 0 < Q.sup id) {j : ℕ} (hj : 0 < j) :
    canonicalMetatile (Q.sup id) j ∈ metatiles Q j ↔ j ∈ explicitParts Q := by
  rw [mem_explicitParts, mem_metatiles, mem_tilings]
  unfold canonicalMetatile
  constructor
  · rintro ⟨⟨hfit, hsep⟩, hind⟩
    by_cases hj1 : j = 1
    · exact Or.inl hj1
    by_cases hjq : j = Q.sup id + 1
    · exact Or.inr (Or.inl hjq)
    rw [ite_eq_right hj1, ite_eq_right hjq] at hfit hsep hind
    have h1 := hfit (j - (Q.sup id + 1)) (by simp)
    have h2 := hfit 0 (by simp)
    refine Or.inr (Or.inr ⟨j - (Q.sup id + 1), ?_, by omega⟩)
    rw [Finset.mem_sdiff, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, fun hm => ?_⟩
    · obtain ⟨s, hs, h⟩ := hind (Q.sup id + 1) (by omega) (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      omega
    · exact hsep (j - (Q.sup id + 1)) (by simp) 0 (by simp) _ hm (by omega) (by omega)
  · rintro (rfl | rfl | ⟨p, hp, rfl⟩)
    · simp only [ite_true]
      refine ⟨⟨by simp, by simp⟩, fun i hi hi1 => by omega⟩
    · rw [ite_eq_right (by omega), ite_eq_left rfl]
      refine ⟨⟨by simp, ?_⟩, fun i hi hiq => ⟨0, by simp, hi, by omega⟩⟩
      intro s hs s' hs' d _ hd0
      simp only [Finset.mem_singleton] at hs hs'
      omega
    · rw [Finset.mem_sdiff, Finset.mem_Icc] at hp
      obtain ⟨⟨hp1, hpq⟩, hpQ⟩ := hp
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show Q.sup id + 1 + p - (Q.sup id + 1) = p by omega]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        omega
      · intro s hs s' hs' d hd hd0 he
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs hs'
        rcases hs with hs | hs <;> rcases hs' with hs' | hs'
        · omega
        · omega
        · exact hpQ (by rwa [show p = d by omega])
        · omega
      · intro i hi hij
        by_cases hiq : i ≤ Q.sup id
        · exact ⟨0, by simp, hi, by omega⟩
        · exact ⟨p, by simp, by omega, by omega⟩

-- Combs starting at `0`, `d` and `d + d'` form one metatile.
private theorem three_mem_metatiles {Q : Finset ℕ} {d d' : ℕ} (hd1 : 1 ≤ d) (hdq : d ≤ Q.sup id)
    (hd'1 : 1 ≤ d') (hd'q : d' ≤ Q.sup id) (hdQ : d ∉ Q) (hd'Q : d' ∉ Q) (hsum : d + d' ∉ Q) :
    ({0, d, d + d'} : Finset ℕ) ∈ metatiles Q (d + d' + Q.sup id + 1) := by
  refine mem_metatiles.mpr ⟨mem_tilings.mpr ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    omega
  · intro s hs s' hs' e he he0 hse
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs hs'
    rcases hs with hs | hs | hs <;> rcases hs' with hs' | hs' | hs'
    all_goals first
      | omega
      | exact hdQ (by rwa [show d = e by omega])
      | exact hd'Q (by rwa [show d' = e by omega])
      | exact hsum (by rwa [show d + d' = e by omega])
  · intro i hi hij
    by_cases h1 : i ≤ d
    · exact ⟨0, by simp, hi, by omega⟩
    by_cases h2 : i ≤ d + d'
    · exact ⟨d, by simp, by omega, by omega⟩
    · exact ⟨d + d', by simp, by omega, by omega⟩

-- Combs starting at `0, d, 2d, …, kd` form one metatile when `q < 2d`.
private theorem chain_mem_metatiles {Q : Finset ℕ} {d : ℕ} (hd1 : 1 ≤ d) (hdq : d ≤ Q.sup id)
    (hdQ : d ∉ Q) (h2d : Q.sup id < 2 * d) (k : ℕ) :
    (Finset.range (k + 1)).image (· * d) ∈ metatiles Q (k * d + Q.sup id + 1) := by
  refine mem_metatiles.mpr ⟨mem_tilings.mpr ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hs
    have : l * d ≤ k * d := Nat.mul_le_mul_right d (by simpa [Nat.lt_succ_iff] using hl)
    omega
  · intro s hs s' hs' e he he0 hse
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.mp hs'
    have hll : l' < l := by
      by_contra hc
      push Not at hc
      have : l * d ≤ l' * d := Nat.mul_le_mul_right d hc
      omega
    have heq : (l - l') * d = e := by rw [Nat.sub_mul]; omega
    have heq' : e ≤ Q.sup id := Finset.le_sup (f := id) he
    rcases Nat.lt_or_ge (l - l') 2 with h2 | h2
    · rw [show l - l' = 1 by omega, one_mul] at heq
      exact hdQ (heq ▸ he)
    · have : 2 * d ≤ (l - l') * d := Nat.mul_le_mul_right d h2
      omega
  · intro i hi hik
    by_cases hik' : i ≤ k * d
    · have hlt : (i - 1) / d < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have h1 := Nat.div_mul_le_self (i - 1) d
      have h2 := Nat.lt_div_mul_add (a := i - 1) (by omega : 0 < d)
      exact ⟨(i - 1) / d * d, Finset.mem_image.mpr ⟨(i - 1) / d,
        Finset.mem_range.mpr (by omega), rfl⟩, by omega, by omega⟩
    · exact ⟨k * d, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩,
        by omega, by omega⟩

-- Condition (i) rules out two gaps outside `Q` whose sum is also outside `Q`.
private theorem no_pair_of_one_mem {Q A : Finset ℕ} (hq : 0 < Q.sup id)
    (hA : ∀ n, restrictedCombinationTotal Q n = compCount A (n + Q.sup id)) (h1 : 1 ∈ A)
    (d d' : ℕ) (hd1 : 1 ≤ d) (hdq : d ≤ Q.sup id) (hd'1 : 1 ≤ d') (hd'q : d' ≤ Q.sup id)
    (hdQ : d ∉ Q) (hd'Q : d' ∉ Q) (hsum : d + d' ∉ Q) : False := by
  have hge : ∀ N, Q.sup id ≤ N → (tilings Q N).card = compCount A N := by
    intro N hN
    have := (total_eq_card_tilings Q (N - Q.sup id)).symm.trans (hA (N - Q.sup id))
    rwa [Nat.sub_add_cancel hN] at this
  have hG : ∀ N, (tilings Q N).card = compCount A N := by
    intro N
    rcases le_or_gt (Q.sup id) N with hN | hN
    · exact hge N hN
    · have hq1 : compCount A (Q.sup id) = 1 := by
        rw [← hge _ le_rfl, tilings_eq_singleton le_rfl, Finset.card_singleton]
      have hmono := compCount_mono A h1
      have ha := hmono (Nat.zero_le N)
      have hb := hmono hN.le
      rw [compCount_zero] at ha
      rw [tilings_eq_singleton hN.le, Finset.card_singleton]
      omega
  have hm : ∀ j, 0 < j → (metatiles Q j).card = if j ∈ A then 1 else 0 := by
    refine coeff_eq_of_rec (G := fun N => (tilings Q N).card) (card_tilings_zero Q)
      (fun N hN => card_tilings_rec Q hN) (fun N hN => ?_)
    simp only [hG]
    exact compCount_rec A hN
  have hle : ∀ j, 0 < j → (metatiles Q j).card ≤ 1 := by
    intro j hj
    rw [hm j hj]
    split_ifs <;> omega
  rcases eq_or_ne d d' with rfl | hdd
  · rcases le_or_gt (2 * d) (Q.sup id) with h2 | h2
    · have hA1 := three_mem_metatiles hd1 hdq hd1 hdq hdQ hdQ hsum
      have hA2 : ({0, d + d} : Finset ℕ) ∈ metatiles Q (d + d + Q.sup id + 1) := by
        have hmem : Q.sup id + 1 + (d + d) ∈ explicitParts Q :=
          mem_explicitParts.mpr (Or.inr (Or.inr ⟨d + d, by
            rw [Finset.mem_sdiff, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, hsum⟩, rfl⟩))
        have := (canonicalMetatile_mem_iff hq (by omega)).mpr hmem
        unfold canonicalMetatile at this
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
          show Q.sup id + 1 + (d + d) - (Q.sup id + 1) = d + d by omega] at this
        rwa [show d + d + Q.sup id + 1 = Q.sup id + 1 + (d + d) by omega]
      have hne : ({0, d, d + d} : Finset ℕ) ≠ {0, d + d} := by
        intro he
        have : d ∈ ({0, d + d} : Finset ℕ) := he ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        omega
      have := Finset.one_lt_card.mpr ⟨_, hA1, _, hA2, hne⟩
      have := hle _ (by omega : 0 < d + d + Q.sup id + 1)
      omega
    · have hmem : ∀ k, k * d + Q.sup id + 1 ∈ A := by
        intro k
        have hcard := hm (k * d + Q.sup id + 1) (by omega)
        have hpos : 0 < (metatiles Q (k * d + Q.sup id + 1)).card :=
          Finset.card_pos.mpr ⟨_, chain_mem_metatiles hd1 hdq hdQ h2 k⟩
        by_contra hk
        rw [ite_eq_right hk] at hcard
        omega
      have hk := Finset.le_sup (f := id) (hmem (A.sup id + 1))
      have : A.sup id + 1 ≤ (A.sup id + 1) * d := Nat.le_mul_of_pos_right _ (by omega)
      simp only [id] at hk
      omega
  · have hA1 := three_mem_metatiles hd1 hdq hd'1 hd'q hdQ hd'Q hsum
    have hA2 := three_mem_metatiles hd'1 hd'q hd1 hdq hd'Q hdQ (by rwa [add_comm])
    rw [show d' + d + Q.sup id + 1 = d + d' + Q.sup id + 1 by omega] at hA2
    have hne : ({0, d, d + d'} : Finset ℕ) ≠ {0, d', d' + d} := by
      intro he
      have : d ∈ ({0, d', d' + d} : Finset ℕ) := he ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      omega
    have := Finset.one_lt_card.mpr ⟨_, hA1, _, hA2, hne⟩
    have := hle _ (by omega : 0 < d + d' + Q.sup id + 1)
    omega

private theorem eq_canonicalMetatile {Q : Finset ℕ} (hq : 0 < Q.sup id)
    (hMC : MetatilesHaveAtMostTwoCombs Q) {j : ℕ} (hj : 0 < j) {P : Finset ℕ}
    (hP : P ∈ metatiles Q j) : P = canonicalMetatile (Q.sup id) j := by
  obtain ⟨hPt, hind⟩ := mem_metatiles.mp hP
  obtain ⟨hfit, -⟩ := mem_tilings.mp hPt
  rcases P.eq_empty_or_nonempty with rfl | hne
  · have hj1 : j = 1 := by
      by_contra hj1
      obtain ⟨s, hs, -⟩ := hind 1 Nat.one_pos (by omega)
      simp at hs
    simp [canonicalMetatile, hj1]
  · obtain ⟨t, htP, htmax⟩ : ∃ t ∈ P, ∀ s ∈ P, s ≤ t :=
      ⟨P.max' hne, P.max'_mem hne, fun s hs => P.le_max' s hs⟩
    have ht := hfit t htP
    have h0 : 0 ∈ P := by
      obtain ⟨s, hs, h⟩ := hind 1 Nat.one_pos (by omega)
      have : s = 0 := by omega
      exact this ▸ hs
    have htj : t = j - (Q.sup id + 1) := by
      obtain ⟨s, hs, h⟩ := hind (j - 1) (by omega) (by omega)
      have := htmax s hs
      omega
    have hsub : ∀ u ∈ P, u = 0 ∨ u = t := by
      intro u hu
      by_contra hne'
      push Not at hne'
      have hu0 : 0 < u := Nat.pos_of_ne_zero hne'.1
      have hut : u < t := lt_of_le_of_ne (htmax u hu) hne'.2
      obtain ⟨i, hi0, hit, hfree⟩ :=
        hMC j P.card P (mem_restrictedOverlapTilings_of_mem hPt) 0 h0 u hu t htP hu0 hut
      obtain ⟨s, hs, h⟩ := hind i hi0 (by omega)
      exact hfree s hs h
    have hPeq : ∀ u, u ∈ P ↔ u = 0 ∨ u = t := fun u =>
      ⟨hsub u, by rintro (rfl | rfl) <;> assumption⟩
    unfold canonicalMetatile
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      ext u
      rw [hPeq u, Finset.mem_singleton, or_self]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      ext u
      rw [hPeq u, Finset.mem_insert, Finset.mem_singleton, ← htj]

private theorem card_metatiles {Q : Finset ℕ} (hq : 0 < Q.sup id)
    (hMC : MetatilesHaveAtMostTwoCombs Q) {j : ℕ} (hj : 0 < j) :
    (metatiles Q j).card = if j ∈ explicitParts Q then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]
    exact ⟨canonicalMetatile (Q.sup id) j, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(canonicalMetatile_mem_iff hq hj).mpr h, fun P hP => eq_canonicalMetatile hq hMC hj hP⟩⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro P hP
    exact h ((canonicalMetatile_mem_iff hq hj).mp (eq_canonicalMetatile hq hMC hj hP ▸ hP))

private theorem total_eq_compCount_explicitParts {Q : Finset ℕ} (hq : 0 < Q.sup id)
    (hMC : MetatilesHaveAtMostTwoCombs Q) (n : ℕ) :
    restrictedCombinationTotal Q n = compCount (explicitParts Q) (n + Q.sup id) := by
  rw [total_eq_card_tilings]
  refine eq_of_rec (G := fun N => (tilings Q N).card) (c := compCount (explicitParts Q))
    (m := fun j => (metatiles Q j).card) (a := fun j => if j ∈ explicitParts Q then 1 else 0)
    ?_ (fun N hN => card_tilings_rec Q hN) (fun N hN => compCount_rec _ hN)
    (fun j hj => card_metatiles hq hMC hj) _
  rw [card_tilings_zero, compCount_zero]

private theorem metatilesHaveAtMostTwoCombs_of_no_pair (Q : Finset ℕ)
    (h : ∀ d d', 1 ≤ d → d ≤ Q.sup id → 1 ≤ d' → d' ≤ Q.sup id → d ∉ Q → d' ∉ Q →
      d + d' ∉ Q → False) :
    MetatilesHaveAtMostTwoCombs Q := by
  intro N k P hP a ha b hb c hc hab hbc
  by_contra hcon
  push Not at hcon
  have hsep := (Finset.mem_filter.mp hP).2
  have hne1 : (P.filter (a < ·)).Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, hab⟩⟩
  have hb1P := Finset.mem_filter.mp (Finset.min'_mem _ hne1)
  have hb1b := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hb, hab⟩)
  set b1 := (P.filter (a < ·)).min' hne1 with hb1
  have hne2 : (P.filter (b1 < ·)).Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hc, by omega⟩⟩
  have hb2P := Finset.mem_filter.mp (Finset.min'_mem _ hne2)
  have hb2c := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hc, (by omega : b1 < c)⟩)
  set b2 := (P.filter (b1 < ·)).min' hne2 with hb2
  have hg1 : b1 ≤ a + Q.sup id := by
    by_cases hac : a + Q.sup id + 1 ≤ c
    · obtain ⟨s, hs, h1, h2⟩ := hcon (a + Q.sup id + 1) (by omega) hac
      have := Finset.min'_le (P.filter (a < ·)) s (Finset.mem_filter.mpr ⟨hs, by omega⟩)
      omega
    · omega
  have hg2 : b2 ≤ b1 + Q.sup id := by
    by_cases hbc' : b1 + Q.sup id + 1 ≤ c
    · obtain ⟨s, hs, h1, h2⟩ := hcon (b1 + Q.sup id + 1) (by omega) hbc'
      have := Finset.min'_le (P.filter (b1 < ·)) s (Finset.mem_filter.mpr ⟨hs, by omega⟩)
      omega
    · omega
  refine h (b1 - a) (b2 - b1) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_
  · intro hm
    exact hsep b1 hb1P.1 a ha (b1 - a) hm (by omega) (by omega)
  · intro hm
    exact hsep b2 hb2P.1 b1 hb1P.1 (b2 - b1) hm (by omega) (by omega)
  · intro hm
    exact hsep b2 hb2P.1 a ha (b1 - a + (b2 - b1)) hm (by omega) (by omega)

end CombTiling

open CombTiling in
/-- **Restricted combinations counted by compositions.** Let $Q$ be a finite set of natural
numbers whose largest element $q$ is positive, and let $S^Q_n$ be the number of subsets of
$\{1, \dots, n\}$ in which no two elements differ by an element of $Q$. Then the following are
equivalent: (i) there is a finite set $A$ of natural numbers containing $1$ such that,
for every $n \ge 0$,
$S^Q_n$ is the number of compositions of $n + q$ with all parts in $A$; (ii) every metatile of
every restricted-overlap tiling with squares and $Q$-combs contains at most two combs.
Moreover, if (ii) holds, then for every $n \ge 0$, $S^Q_n$ is the number of compositions of
$n + q$ in which every part is $1$, $q + 1$, or $q + 1 + p$ for some
$p \in \{1, \dots, q\} \setminus Q$.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Lemma 15. -/
public theorem restrictedCombinationTotal_eq_card_compositions_iff_metatiles
    (Q : Finset ℕ) (hq : 0 < Q.sup id) :
    ((∃ A : Finset ℕ, 1 ∈ A ∧ ∀ n, restrictedCombinationTotal Q n =
        Nat.card {c : Composition (n + Q.sup id) // ∀ b ∈ c.blocks, b ∈ A}) ↔
      MetatilesHaveAtMostTwoCombs Q) ∧
    (MetatilesHaveAtMostTwoCombs Q → ∀ n, restrictedCombinationTotal Q n =
      Nat.card {c : Composition (n + Q.sup id) // ∀ b ∈ c.blocks,
        b = 1 ∨ b = Q.sup id + 1 ∨ ∃ p ∈ Finset.Icc 1 (Q.sup id) \ Q, b = Q.sup id + 1 + p}) := by
  refine ⟨⟨fun ⟨A, h1, hA⟩ =>
      metatilesHaveAtMostTwoCombs_of_no_pair Q (no_pair_of_one_mem hq hA h1),
    fun hMC => ⟨explicitParts Q, mem_explicitParts.mpr (Or.inl rfl),
      total_eq_compCount_explicitParts hq hMC⟩⟩, fun hMC n => ?_⟩
  simpa only [compCount, mem_explicitParts] using total_eq_compCount_explicitParts hq hMC n

end MetaMathlibExt
