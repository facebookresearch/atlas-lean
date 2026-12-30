/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/775.lean` (google-deepmind/formal-conjectures, commit
a068a0b37e7092784c4d06f8f9ac42bc6b130e8b):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
Adapted portions: the hypergraph definitions, the definition of the conjecture and the statement
that it holds.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import MathlibExt.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numbers of clique sizes in 3-uniform hypergraphs and graphs

A clique is a maximal complete subgraph. `conjecture_holds` proves that the number of distinct
clique sizes of a 3-uniform hypergraph on `n` vertices is at most `n - f(n)` for large `n`, for some
`f(n)` tending to infinity, and that the largest number of distinct clique sizes of a graph on `n`
vertices is `n - log₂ n + O(1)` (Erdős Problem 775).

The statement is ported from Formal Conjectures, `ErdosProblems/775.lean`, with the hypergraph
definitions from its `FormalConjecturesForMathlib`. Graph clique sizes reuse
`SimpleGraph.maximalCliqueSizes`.
-/

@[expose] public section

open Filter

namespace MathlibExt.Combinatorics.ErdosProblem775Wanted

/-- A 3-uniform hypergraph: a set of 3-element finsets of vertices. -/
structure ThreeUniformHypergraph (V : Type) where
  /-- The edges, as sets of vertices (of size 3, by `uniform`). -/
  edges : Set (Finset V)
  uniform : ∀ e ∈ edges, e.card = 3

namespace ThreeUniformHypergraph

/-- `S` spans a complete subgraph of `H`. -/
def IsCompleteSubgraph {V : Type} (H : ThreeUniformHypergraph V)
    (S : Finset V) : Prop :=
  ∀ e : Finset V, e ⊆ S → e.card = 3 → e ∈ H.edges

/-- The set of sizes of the cliques (maximal complete subgraphs) of `H`. -/
def cliqueSizes {V : Type} (H : ThreeUniformHypergraph V) : Set ℕ :=
  { k | ∃ S : Finset V, Maximal (IsCompleteSubgraph H) S ∧ S.card = k }

end ThreeUniformHypergraph

/-- Clique-size counts in hypergraphs and graphs. -/
def conjecture : Prop :=
  (¬ ∃ C : ℕ, ∃ᶠ n : ℕ in atTop, ∃ H : ThreeUniformHypergraph (Fin n),
    n - C ≤ (ThreeUniformHypergraph.cliqueSizes H).ncard) ∧
  (∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ᶠ n : ℕ in atTop, ∀ H : ThreeUniformHypergraph (Fin n),
      (ThreeUniformHypergraph.cliqueSizes H).ncard + f n ≤ n) ∧
  (∃ C : ℝ, ∀ n : ℕ, ∃ G : SimpleGraph (Fin n),
    (n : ℝ) - Real.logb 2 (n : ℝ) - C ≤ ((G.maximalCliqueSizes).ncard : ℝ)) ∧
  (∃ C : ℝ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    ((G.maximalCliqueSizes).ncard : ℝ) ≤ (n : ℝ) - Real.logb 2 (n : ℝ) + C)

section

open Finset

/-! ### Hypergraphs -/

/-- If each of `r` sets of natural numbers has at most `2 ^ j` elements for each of its members `j`,
then their union misses at least `c` of the numbers below `n`, for all large `n`. -/
private lemma exists_le_card_sdiff_biUnion (r c : ℕ) : ∃ N : ℕ, ∀ {ι : Type} [DecidableEq ι]
    (I : Finset ι) (S : ι → Finset ℕ), I.card ≤ r → (∀ i ∈ I, ∀ j ∈ S i, (S i).card ≤ 2 ^ j) →
    ∀ n ≥ N, c ≤ (range n \ I.biUnion S).card := by
  induction r with
  | zero =>
    refine ⟨c, fun I S hI _ n hn => ?_⟩
    obtain rfl := card_eq_zero.mp (Nat.le_zero.mp hI)
    rwa [biUnion_empty, sdiff_empty, card_range]
  | succ r ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max N ((r + 1) * 2 ^ N + c), fun I S hI hS n hn => ?_⟩
    by_cases h : ∃ i ∈ I, ∀ j ∈ S i, N ≤ j
    · -- this set has no member below `N`, so the others already miss enough numbers there
      obtain ⟨i, hi, hj⟩ := h
      refine (hN (I.erase i) S (by rw [card_erase_of_mem hi]; omega)
        (fun k hk => hS k (mem_of_mem_erase hk)) N le_rfl).trans (card_le_card fun x hx => ?_)
      simp only [Finset.mem_sdiff, mem_range, mem_biUnion, mem_erase] at hx ⊢
      refine ⟨by omega, fun ⟨k, hk, hxk⟩ => hx.2 ⟨k, ⟨?_, hk⟩, hxk⟩⟩
      rintro rfl
      exact (hj x hxk).not_gt hx.1
    · -- all sets are bounded in terms of `N`
      push Not at h
      have hle : (I.biUnion S).card ≤ (r + 1) * 2 ^ N :=
        (card_biUnion_le_card_mul I S (2 ^ N) fun i hi => by
          obtain ⟨j, hj, hjN⟩ := h i hi
          exact (hS i hi j hj).trans (Nat.pow_le_pow_right two_pos hjN.le)).trans
          (Nat.mul_le_mul_right _ hI)
      have := le_card_sdiff (I.biUnion S) (range n)
      rw [card_range] at this
      omega

/-- If `P` holds for the empty set, then the maximal sets with `P` form a finset `Q`, and for some
`K` in `Q` they have at most `|K| + 1` distinct sizes. -/
private lemma exists_maximal_finset {n : ℕ} {P : Finset (Fin n) → Prop} (h : P ∅) :
    ∃ (Q : Finset (Finset (Fin n))) (K : Finset (Fin n)), (∀ A ∈ Q, Maximal P A) ∧ K ∈ Q ∧
      {k | ∃ S, Maximal P S ∧ S.card = k} = Q.image card ∧ (Q.image card).card ≤ K.card + 1 := by
  classical
  obtain ⟨A, -, hA⟩ := Finite.exists_le_maximal h
  obtain ⟨K, hK, hmax⟩ := (univ.filter (Maximal P)).exists_max_image card ⟨A, by simpa using hA⟩
  refine ⟨univ.filter (Maximal P), K, by simp, hK, by ext; simp, ?_⟩
  rw [← card_range (K.card + 1)]
  exact card_le_card (image_subset_iff.mpr fun B hB => mem_range_succ_iff.mpr (hmax B hB))

/-- If the sets in `Q` are determined by their members outside `A`, there are at most
`2 ^ (n - |A|)` of them. -/
private lemma card_le_two_pow {n : ℕ} {Q : Finset (Finset (Fin n))} (A : Finset (Fin n))
    (h : ∀ B ∈ Q, ∀ C ∈ Q, B \ A = C \ A → B ⊆ C) : Q.card ≤ 2 ^ (n - A.card) := by
  calc
    Q.card ≤ (univ \ A).powerset.card :=
      card_le_card_of_injOn (· \ A) (fun B _ => by simp) fun B hB C hC e =>
        (h B hB C hC e).antisymm (h C hC B hB e.symm)
    _ = 2 ^ (n - A.card) := by rw [card_powerset, card_univ_sdiff, Fintype.card_fin]

/-- Let `K` and `A` be complete. Among the cliques with the same vertices outside `K` as `A`, each
one is determined by its vertices outside `A`. -/
private lemma subset_of_sdiff_eq {V : Type} [DecidableEq V] {H : ThreeUniformHypergraph V}
    {K A B C : Finset V} (hK : H.IsCompleteSubgraph K) (hA : H.IsCompleteSubgraph A)
    (hB : H.IsCompleteSubgraph B) (hC : Maximal H.IsCompleteSubgraph C)
    (hBK : B \ K = A \ K) (hCK : C \ K = A \ K) (h : B \ A = C \ A) : B ⊆ C := by
  refine subset_union_right.trans (hC.2 (y := C ∪ B) (fun e he hcard => ?_) subset_union_left)
  -- otherwise `e` has a vertex outside each of the four sets, and these vertices are distinct
  by_contra hnot
  have hmem {X : Finset V} (hX : H.IsCompleteSubgraph X) : ∃ x ∈ e, x ∉ X :=
    not_subset.mp fun hs => hnot (hX e hs hcard)
  obtain ⟨u, hu, huB⟩ := hmem hB
  obtain ⟨v, hv, hvC⟩ := hmem hC.1
  obtain ⟨p, hp, hpK⟩ := hmem hK
  obtain ⟨q, hq, hqA⟩ := hmem hA
  have hBK' (x) : x ∈ B ∧ x ∉ K ↔ x ∈ A ∧ x ∉ K := by simp only [← Finset.mem_sdiff, hBK]
  have hCK' (x) : x ∈ C ∧ x ∉ K ↔ x ∈ A ∧ x ∉ K := by simp only [← Finset.mem_sdiff, hCK]
  have h' (x) : x ∈ B ∧ x ∉ A ↔ x ∈ C ∧ x ∉ A := by simp only [← Finset.mem_sdiff, h]
  have he' (x) (hx : x ∈ e) : x ∈ C ∨ x ∈ B := mem_union.mp (he hx)
  clear hBK hCK h he hmem hnot
  have h4 : ({u, v, p, q} : Finset V).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair] <;> grind
  have := card_le_card (show {u, v, p, q} ⊆ e by simp [insert_subset_iff, *])
  omega

/-- For large `n`, every 3-uniform hypergraph on `n` vertices has at most `n - c` clique sizes. -/
private lemma exists_cliqueSizes_add_le (c : ℕ) : ∃ N : ℕ, ∀ n ≥ N,
    ∀ H : ThreeUniformHypergraph (Fin n), H.cliqueSizes.ncard + c ≤ n := by
  obtain ⟨N, hN⟩ := exists_le_card_sdiff_biUnion (2 ^ c) (c + 1)
  refine ⟨N, fun n hn H => ?_⟩
  by_contra! hlt
  obtain ⟨Q, K, hQ, hKQ, hsizes, hK⟩ := exists_maximal_finset (P := H.IsCompleteSubgraph)
    fun e he hcard => by simp [subset_empty.mp he] at hcard
  rw [ThreeUniformHypergraph.cliqueSizes, hsizes, Set.ncard_coe_finset] at hlt
  -- group the cliques by their vertices outside `K`, and record how many vertices they miss
  let S (T : Finset (Fin n)) := (Q.filter fun A => A \ K = T).image fun A => n - A.card
  have hmiss : c + 1 ≤ (range (n + 1) \ (univ \ K).powerset.biUnion S).card := by
    refine hN _ S ?_ (fun T _ j hj => ?_) (n + 1) (by omega)
    · rw [card_powerset, card_univ_sdiff, Fintype.card_fin]
      exact Nat.pow_le_pow_right two_pos (by omega)
    · obtain ⟨A, hA, rfl⟩ := mem_image.mp hj
      obtain ⟨hAQ, rfl⟩ := mem_filter.mp hA
      refine card_image_le.trans (card_le_two_pow A fun B hB C hC h => ?_)
      rw [mem_filter] at hB hC
      exact subset_of_sdiff_eq (hQ K hKQ).1 (hQ A hAQ).1 (hQ B hB.1).1 (hQ C hC.1) hB.2 hC.2 h
  have hle : (Q.image card).card ≤ (range (n + 1) ∩ (univ \ K).powerset.biUnion S).card := by
    refine card_le_card_of_injOn (n - ·) (fun k hk => ?_) fun a ha b hb h => ?_
    · obtain ⟨A, hA, rfl⟩ := mem_image.mp hk
      exact mem_inter.mpr ⟨mem_range.mpr (Nat.sub_lt_succ ..), mem_biUnion.mpr
        ⟨A \ K, by simp, mem_image_of_mem _ (mem_filter.mpr ⟨hA, rfl⟩)⟩⟩
    · obtain ⟨A, _, rfl⟩ := mem_image.mp ha
      obtain ⟨B, _, rfl⟩ := mem_image.mp hb
      have hA : A.card ≤ n := by simpa using card_le_univ A
      have hB : B.card ≤ n := by simpa using card_le_univ B
      dsimp only at h
      omega
  have := card_sdiff_add_card_inter (range (n + 1)) ((univ \ K).powerset.biUnion S)
  rw [card_range] at this
  omega

/-! ### The upper bound for graphs -/

/-- Every graph on `n` vertices has at most `n - log₂ n + 2` clique sizes, with the logarithm
rounded up. -/
private lemma ncard_maximalCliqueSizes_add_clog_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.maximalCliqueSizes.ncard + Nat.clog 2 n ≤ n + 2 := by
  obtain ⟨Q, K, hQ, hKQ, hsizes, hK⟩ := exists_maximal_finset
    (P := fun T : Finset (Fin n) => G.IsClique T) (by simp)
  rw [SimpleGraph.maximalCliqueSizes, hsizes, Set.ncard_coe_finset]
  have hpow : (Q.image card).card ≤ 2 ^ (n - K.card) := by
    refine card_image_le.trans (card_le_two_pow K fun B hB C hC h => ?_)
    refine subset_union_right.trans ((hQ C hC).2 (y := C ∪ B) (fun x hx y hy hxy => ?_)
      subset_union_left)
    have h' (x) : x ∈ B ∧ x ∉ K ↔ x ∈ C ∧ x ∉ K := by simp only [← Finset.mem_sdiff, h]
    have hB' := @(hQ B hB).1 x
    have hC' := @(hQ C hC).1 x
    have hK' := @(hQ K hKQ).1 x
    simp only [coe_union, Set.mem_union, mem_coe] at *
    grind
  rcases le_or_gt (Nat.clog 2 n) (n - K.card + 1) with h | h
  · have : K.card ≤ n := by simpa using card_le_univ K
    omega
  · rw [Nat.lt_clog_iff_pow_lt one_lt_two, pow_succ] at h
    have : Nat.clog 2 n ≤ n / 2 + 1 := Nat.clog_le_of_le_pow (by
      have := (n / 2).lt_two_pow_self
      rw [pow_succ]
      omega)
    omega

/-! ### The lower bound for graphs -/

/-- Every `S < 2 ^ l` is a sum of `l` natural numbers whose subset sums take all values up to
`S`. -/
private lemma exists_weights (l : ℕ) : ∀ S < 2 ^ l, ∃ w : Fin l → ℕ, ∑ i, w i = S ∧
    ∀ x ≤ S, ∃ u : Finset (Fin l), ∑ i ∈ u, w i = x := by
  induction l with
  | zero => exact fun S hS => ⟨fun _ => 0, by simp_all, fun x hx => ⟨∅, by simp_all⟩⟩
  | succ l ih =>
    intro S hS
    obtain ⟨w, hw, hsub⟩ := ih (S / 2) (by rw [pow_succ] at hS; omega)
    refine ⟨Fin.cons (S - S / 2) w, ?_, fun x hx => ?_⟩
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hw]
      omega
    · by_cases h : x ≤ S / 2
      · obtain ⟨u, hu⟩ := hsub x h
        exact ⟨u.map (Fin.succEmb l), by simpa using hu⟩
      · obtain ⟨u, hu⟩ := hsub (x - (S - S / 2)) (by omega)
        refine ⟨insert 0 (u.map (Fin.succEmb l)), ?_⟩
        rw [sum_insert (by simp [Fin.succ_ne_zero])]
        simp only [sum_map, Fin.coe_succEmb, Fin.cons_zero, Fin.cons_succ, hu]
        omega

/-- Take the graph whose vertices are those of `O` and of a clique `K`, with adjacency `r` on `O`
(the diagonal included) and `N` between `O` and `K`. It has a maximal clique with `k` vertices, `T`
in `O` and `U` in `K`. -/
private def HasClique {O K : Type} (r : O → O → Prop) (N : O → K → Prop) (k : ℕ) : Prop :=
  ∃ (T : Finset O) (U : Finset K), (∀ s, s ∈ T ↔ (∀ t ∈ T, r s t) ∧ ∀ x ∈ U, N s x) ∧
    (∀ x, x ∈ U ↔ ∀ t ∈ T, N t x) ∧ T.card + U.card = k

/-- If `HasClique` gives every size in `A`, then some graph on `n` vertices has at least `|A|`
clique sizes, where `n` is the number of vertices in `O` and `K`. -/
private lemma exists_graph {O K : Type} [Fintype O] [Fintype K] {r : O → O → Prop}
    (hr : ∀ s t, r s t → r t s) (N : O → K → Prop) {n : ℕ}
    (hn : Fintype.card O + Fintype.card K = n) (A : Finset ℕ) (h : ∀ k ∈ A, HasClique r N k) :
    ∃ G : SimpleGraph (Fin n), A.card ≤ G.maximalCliqueSizes.ncard := by
  let e : O ⊕ K ≃ Fin n := Fintype.equivFinOfCardEq (Fintype.card_sum.trans hn)
  let c : O ⊕ K → O ⊕ K → Prop
    | .inl s, .inl t => r s t
    | .inl s, .inr x | .inr x, .inl s => N s x
    | .inr _, .inr _ => True
  have hc (v w) (h : c v w) : c w v := by
    rcases v with v | v <;> rcases w with w | w <;> first | exact hr _ _ h | exact h
  let G : SimpleGraph (Fin n) :=
    { Adj := fun v w => v ≠ w ∧ c (e.symm v) (e.symm w)
      symm := ⟨fun _ _ h => ⟨h.1.symm, hc _ _ h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  obtain ⟨Q, -, -, -, hsizes, -⟩ := exists_maximal_finset
    (P := fun T : Finset (Fin n) => G.IsClique T) (by simp)
  refine ⟨G, ?_⟩
  rw [SimpleGraph.maximalCliqueSizes, hsizes, Set.ncard_coe_finset]
  refine card_le_card fun k hk => ?_
  rw [← mem_coe, ← hsizes]
  obtain ⟨T, U, hT, hU, rfl⟩ := h k hk
  have full (v) : v ∈ T.disjSum U ↔ ∀ w ∈ T.disjSum U, c v w := by
    rcases v with s | x
    · simpa [c] using hT s
    · simpa [c] using hU x
  refine ⟨(T.disjSum U).map e.toEmbedding,
    ⟨fun v hv w hw hne => ⟨hne, ?_⟩, fun S hS hle v hv => ?_⟩, by simp⟩
  · exact (full _).mp (by simpa using hv) _ (by simpa using hw)
  · rw [mem_map_equiv, full]
    intro w hw
    by_cases hvw : v = e w
    · exact (full _).mp (by simpa [hvw] using hw) w hw
    · simpa using (hS hv (hle (mem_map_of_mem e.toEmbedding hw)) hvw).2

/-- The centres of `2 * p + 3` blocks, in two groups. -/
private abbrev Centre (p : ℕ) := Fin p ⊕ Fin (p + 3)

/-- The vertices outside the large clique: the centres and two selectors. -/
private abbrev Outer (p : ℕ) := Centre p ⊕ Bool

/-- The large clique: `b i + 1` leaves in each block `i`, and `p` rows of `2 * p` vertices. -/
private abbrev Inner {p : ℕ} (b : Centre p → ℕ) :=
  ((i : Centre p) × Fin (b i + 1)) ⊕ (Fin p × Fin (2 * p))

/-- The centres form a clique, and the selectors see only the first `p` centres. -/
private def outerAdj {p : ℕ} : Outer p → Outer p → Prop
  | .inl _, .inl _ | .inl (.inl _), .inr _ | .inr _, .inl (.inl _) => True
  | .inl (.inr _), .inr _ | .inr _, .inl (.inr _) => False
  | .inr c, .inr d => c = d

/-- A centre sees the leaves of all other blocks. Each of the first `p` centres sees just its own
row and the other centres see all rows. A selector sees no leaf, and an initial segment of each
row. -/
private def innerAdj {p : ℕ} (b : Centre p → ℕ) : Outer p → Inner b → Prop
  | .inl i, .inl y => y.1 ≠ i
  | .inl (.inl i), .inr z => z.1 = i
  | .inl (.inr _), .inr _ => True
  | .inr _, .inl _ => False
  | .inr c, .inr z => z.2.val ≤ z.1 + c.toNat * p

/-- The vertices of the rows seen by each of the first `p` centres that is not in `u`. -/
private def rows {p : ℕ} (u : Finset (Fin p)) : Finset (Fin p × Fin (2 * p)) :=
  univ.filter fun z => ∀ i ∉ u, z.1 = i

/-- The clique with the leaves of the blocks in `u₁` and `u₂` and the centres of the others. -/
private lemma hasClique_leaves {p : ℕ} (b : Centre p → ℕ) (u₁ : Finset (Fin p))
    (u₂ : Finset (Fin (p + 3))) : HasClique outerAdj (innerAdj b)
      (2 * p + 3 + (∑ i ∈ u₁, b (.inl i) + (rows u₁).card + ∑ i ∈ u₂, b (.inr i))) := by
  let u := u₁.disjSum u₂
  have hT (q : Outer p → Prop) : (∀ t ∈ uᶜ.disjSum ∅, q t) ↔ ∀ i ∉ u, q (.inl i) := by
    simp only [Sum.forall (p := fun t => t ∈ uᶜ.disjSum ∅ → q t), inl_mem_disjSum, mem_compl,
      inr_mem_disjSum, notMem_empty, false_implies, implies_true, and_true]
  have hU (q : Inner b → Prop) : (∀ x ∈ (u.sigma fun _ => univ).disjSum (rows u₁), q x) ↔
      (∀ i ∈ u, ∀ y, q (.inl ⟨i, y⟩)) ∧ ∀ z ∈ rows u₁, q (.inr z) := by
    simp only [Sum.forall (p := fun x => x ∈ (u.sigma fun _ => univ).disjSum (rows u₁) → q x),
      Sigma.forall, inl_mem_disjSum, inr_mem_disjSum, mem_sigma, mem_univ, and_true]
    grind
  refine ⟨uᶜ.disjSum ∅, (u.sigma fun _ => univ).disjSum (rows u₁), fun s => ?_, fun x => ?_, ?_⟩
  · rw [hT, hU]
    rcases s with i | c
    · simp only [inl_mem_disjSum, mem_compl, outerAdj, implies_true, true_and, innerAdj]
      refine ⟨fun hi => ⟨fun j hj _ h => hi (h ▸ hj), fun z hz => ?_⟩, fun h hi => h.1 i hi 0 rfl⟩
      rcases i with i | i
      · exact (mem_filter.mp hz).2 i fun h => hi (inl_mem_disjSum.mpr h)
      · trivial
    · simp only [inr_mem_disjSum, notMem_empty, false_iff]
      intro h
      by_cases h0 : .inr 0 ∈ u
      · exact h.2.1 _ h0 0
      · exact h.1 _ h0
  · rw [hT]
    rcases x with ⟨i, y⟩ | z
    · simp only [inl_mem_disjSum, mem_sigma, mem_univ, and_true, innerAdj]
      grind
    · simp [rows, innerAdj, Sum.forall, u]
  · have := card_le_univ u
    have : ∑ i ∈ u, b i = ∑ i ∈ u₁, b (.inl i) + ∑ i ∈ u₂, b (.inr i) := sum_disjSum ..
    simp only [card_disjSum, card_compl, card_empty, card_sigma, card_univ, Fintype.card_fin,
      Fintype.card_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at *
    omega

/-- The clique of a selector, one of the first `p` centres and the vertices of its row that the
selector sees. -/
private lemma hasClique_selector {p : ℕ} (b : Centre p → ℕ) (i : Fin p) (c : Bool) :
    HasClique outerAdj (innerAdj b) (i + c.toNat * p + 3) := by
  have hi : i + c.toNat * p < 2 * p := by cases c <;> simp <;> omega
  refine ⟨{.inl (.inl i), .inr c}, disjSum ∅ ({i} ×ˢ Iic ⟨i + c.toNat * p, hi⟩), fun s => ?_,
    fun x => ?_, ?_⟩
  · rcases s with (j | j) | d
    · suffices j = i ↔ ∀ k ≤ (⟨i + c.toNat * p, hi⟩ : Fin (2 * p)), i = j by
        simpa [outerAdj, innerAdj]
      exact ⟨fun h _ _ => h.symm, fun h => (h _ le_rfl).symm⟩
    · simp [outerAdj]
    · suffices d = c → ∀ k ≤ (⟨i + c.toNat * p, hi⟩ : Fin (2 * p)), k.val ≤ i + d.toNat * p by
        simpa [outerAdj, innerAdj]
      rintro rfl k hk
      exact hk
  · rcases x with y | z
    · simp [innerAdj]
    · simp only [inr_mem_disjSum, mem_product, mem_singleton, mem_Iic, Fin.le_def, innerAdj,
        forall_mem_insert, forall_eq]
      grind
  · simp only [card_disjSum, card_empty, card_product, card_singleton, Fin.card_Iic,
      card_pair (show (.inl (.inl i) : Outer p) ≠ .inr c by simp)]
    omega

/-- Give the first `p` blocks `D * (2 ^ p - 1) + p` leaves in total and the others `S + p + 3`. If
`S` is large enough for `D` and `p`, all but at most `2 * p + 7` of the sizes up to `n` occur. -/
private lemma exists_graph_of_block_sizes {p D S n : ℕ} (hp : 2 ≤ p) (hD : 0 < D)
    (hS : S < 2 ^ (p + 3)) (hDS : D + 2 * p ^ 2 ≤ S + 1)
    (hn : 4 * p + 8 + D * (2 ^ p - 1) + 2 * p ^ 2 + S = n) :
    ∃ G : SimpleGraph (Fin n), n ≤ G.maximalCliqueSizes.ncard + 2 * p + 7 := by
  obtain ⟨w, hw, hsubw⟩ := exists_weights p (2 ^ p - 1) (Nat.sub_lt (Nat.two_pow_pos p) one_pos)
  obtain ⟨v, hv, hsubv⟩ := exists_weights (p + 3) S hS
  let b : Centre p → ℕ := Sum.elim (fun i => D * w i) v
  have hcard : Fintype.card (Outer p) + Fintype.card (Inner b) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_sigma,
      Fintype.card_prod, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, b,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_sum, hw, hv]
    rw [← hn]
    ring
  have hrows : Fintype.card (Fin p × Fin (2 * p)) = 2 * p ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  -- choose the leaves in the first `p` blocks so that the other blocks can make up the rest
  have hfirst (x : ℕ) (hx : x ≤ D * (2 ^ p - 1) + 2 * p ^ 2 + S) : ∃ u : Finset (Fin p),
      D * ∑ i ∈ u, w i + (rows u).card ≤ x ∧ x ≤ D * ∑ i ∈ u, w i + (rows u).card + S := by
    by_cases h0 : x ≤ S
    · have : rows (∅ : Finset (Fin p)) = ∅ := eq_empty_of_forall_notMem fun z hz => by
        have h := (mem_filter.mp hz).2
        have := (h ⟨0, by omega⟩ (notMem_empty _)).symm.trans (h ⟨1, by omega⟩ (notMem_empty _))
        simp at this
      exact ⟨∅, by simpa [this] using h0⟩
    by_cases h1 : D * (2 ^ p - 1) + 2 * p ^ 2 ≤ x
    · have : rows (univ : Finset (Fin p)) = univ := by simp [rows]
      exact ⟨univ, by rw [this, card_univ, hrows, hw]; omega⟩
    · obtain ⟨u, hu⟩ := hsubw ((x - 2 * p ^ 2) / D) (Nat.div_le_of_le_mul (by omega))
      have := card_le_univ (rows u)
      have := Nat.div_add_mod (x - 2 * p ^ 2) D
      have := Nat.mod_lt (x - 2 * p ^ 2) hD
      exact ⟨u, by rw [hu]; omega⟩
  obtain ⟨G, hG⟩ := exists_graph (r := outerAdj) (fun s t h => by
      rcases s with (s | s) | s <;> rcases t with (t | t) | t <;> first | exact h.symm | exact h)
    (innerAdj b) hcard (Icc 3 (2 * p + 3 + (D * (2 ^ p - 1) + 2 * p ^ 2 + S))) fun k hk => by
      obtain ⟨hk3, hk⟩ := mem_Icc.mp hk
      by_cases h1 : k - 3 < p
      · simpa [Nat.sub_add_cancel hk3] using hasClique_selector b ⟨k - 3, h1⟩ false
      by_cases h2 : k - 3 < 2 * p
      · have := hasClique_selector b ⟨k - 3 - p, by omega⟩ true
        rwa [show k - 3 - p + true.toNat * p + 3 = k by simp; omega] at this
      obtain ⟨u₁, h3, h4⟩ := hfirst (k - (2 * p + 3)) (by omega)
      obtain ⟨u₂, h5⟩ := hsubv (k - (2 * p + 3) - (D * ∑ i ∈ u₁, w i + (rows u₁).card)) (by omega)
      have := hasClique_leaves b u₁ u₂
      simp only [b, Sum.elim_inl, Sum.elim_inr, ← mul_sum, h5] at this
      rwa [show 2 * p + 3 + _ = k by omega] at this
  rw [Nat.card_Icc] at hG
  exact ⟨G, by omega⟩

/-- Some graph on `n` vertices has at least `n - log₂ n - 256` clique sizes, with the logarithm
rounded down. -/
private lemma exists_le_ncard_maximalCliqueSizes (n : ℕ) : ∃ G : SimpleGraph (Fin n),
    n ≤ G.maximalCliqueSizes.ncard + Nat.log 2 n + 256 := by
  rcases lt_or_ge n 256 with hn | hn
  · exact ⟨⊥, by omega⟩
  obtain ⟨p, hp⟩ : ∃ p, p = Nat.log 2 n / 2 := ⟨_, rfl⟩
  have h8 : 8 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn
  have hlow : 2 ^ p * 2 ^ p ≤ n := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_log_le_self 2 (by omega))
  have hupp : n < 2 ^ p * (4 * 2 ^ p) := by
    refine (Nat.lt_pow_succ_log_self one_lt_two n).trans_le ?_
    rw [show 2 ^ p * (4 * 2 ^ p) = 2 ^ (p + (2 + p)) by rw [pow_add, pow_add]; norm_num]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have hsq (q : ℕ) (hq : 4 ≤ q) : 4 * q ≤ q ^ 2 ∧ q ^ 2 ≤ 2 ^ q := by
    refine ⟨by nlinarith, ?_⟩
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ q hq ih => rw [pow_succ 2]; nlinarith
  obtain ⟨h4p, hsq⟩ := hsq p (by omega)
  have h16 : 16 * 2 ^ p ≤ 2 ^ p * 2 ^ p :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (n := 2) (i := 4) two_pos (by omega))
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 4 * p + 7 + 4 * p ^ 2 ≤ n by omega)
  obtain ⟨D, r, hr, rfl⟩ : ∃ D r, r < 2 ^ p ∧ m = 2 ^ p * D + r :=
    ⟨m / 2 ^ p, m % 2 ^ p, Nat.mod_lt m (Nat.two_pow_pos p), (Nat.div_add_mod m _).symm⟩
  have hD : D < 4 * 2 ^ p := Nat.lt_of_mul_lt_mul_left (a := 2 ^ p) (by omega)
  have hD0 : 0 < D := by
    by_contra! h
    rw [Nat.le_zero.mp h] at hm
    omega
  have hDp := Nat.le_mul_of_pos_left D (Nat.two_pow_pos p)
  obtain ⟨G, hG⟩ := exists_graph_of_block_sizes (p := p) (D := D) (S := D + r + 2 * p ^ 2 - 1)
    (n := n) (by omega) hD0 (by rw [pow_add]; omega) (by omega)
    (by rw [Nat.mul_sub_one, mul_comm D]; omega)
  exact ⟨G, by omega⟩

end

/--
**The registered form of Erdős Problem 775, as a statement.** The conjunction of two statements on
$3$-uniform hypergraphs and two bounds for graphs, where a clique is a maximal complete subgraph and
the clique sizes of a hypergraph or graph are the distinct sizes of its cliques: first, there is no
natural number $C$ such that for infinitely many $n$ some $3$-uniform hypergraph on $n$ vertices has
at least $n - C$ clique sizes; second, there is a function $f$ from the natural numbers to
themselves with $f(n) \to \infty$ such that, for all sufficiently large $n$, every $3$-uniform
hypergraph on $n$ vertices has at most $n - f(n)$ clique sizes; third, there is a real number $C$
such that for every $n$ some simple graph on $n$ vertices has at least $n - \log_2 n - C$ clique
sizes; fourth, there is a real number $C$ such that for every $n$ every simple graph on $n$ vertices
has at most $n - \log_2 n + C$ clique sizes.

Whether there is a $3$-uniform hypergraph on $n$ vertices that contains cliques (maximal complete
subgraphs) of at least $n - O(1)$ different sizes is posed in Erdős Problems, Problem 775
(erdosproblems.com/775), which reports (as of 28 November 2026) “The answer is no, as proved by Gao”
(J. Gao, On cliques in hypergraphs, J. Combin. Theory Ser. B 180 (2026), 84–93; arXiv:2510.14804).

As of 7 December 2026, the first hypergraph part is settled by Theorem 1.1 of J. Gao, “On cliques in
hypergraphs”, J. Combin. Theory Ser. B 180 (2026), 84–93 (text and numbering of arXiv:2510.14804v3):
“For any integers $k\geq 3$ and $C\geq 0$, there exists a constant $N=N(k,C)$ such that for all
$n\geq N$, every $n$-vertex $k$-uniform hypergraph contains no more than $n-C$ different sizes of
cliques.” The second is settled by the paper's abstract: “We prove that for any $k \ge 3$, every
$k$-uniform hypergraph on $n$ vertices contains at most $n - \omega(1)$ different sizes of cliques
(maximal complete subgraphs). In particular, the 3-uniform case answers a question of Erdős.” The
two bounds for graphs are stated in Gao (2026, §1) as results of Spencer (1971) and Moon–Moser
(1965); those papers were not read here, so this line does not record those parts as settled.
Section 1 of Gao's paper, where $\log$ is to the base $2$ and $g(n,k)$ is “the largest possible
number of distinct clique sizes in a $k$-uniform hypergraph of $n$ vertices”, attributes them to J.
W. Moon and L. Moser (1965), who proved “$n-\log n-2\log\log n<g(n,2)\leq n-\lfloor\log n\rfloor$”,
and to J. H. Spencer (1971), who proved “that $g(n,2)>n-\log n-O(1)$”.

Source: J. Gao, On cliques in hypergraphs, J. Combin. Theory Ser. B 180 (2026), 84–93,
https://doi.org/10.1016/j.jctb.2026.07.001 (arXiv:2510.14804v3); J. W. Moon and L. Moser, On cliques
in graphs, Israel J. Math. 3(1) (1965), 23–28, https://doi.org/10.1007/BF02760024; J. H. Spencer, On
cliques in graphs, Israel J. Math. 9(4) (1971), 419–421, https://doi.org/10.1007/BF02771457; J.
Yang, L. Yu and L. Zhang, On the distinct maximal-clique sizes in k-uniform hypergraphs,
arXiv:2607.27837v2 (2026, unrefereed), https://arxiv.org/abs/2607.27837; Erdős Problems #775,
https://www.erdosproblems.com/775.
-/
public theorem conjecture_holds : conjecture := by
  refine ⟨?_, ?_, ⟨256, fun n => ?_⟩, ⟨2, fun n G => ?_⟩⟩
  · rintro ⟨c, h⟩
    obtain ⟨N, hN⟩ := exists_cliqueSizes_add_le (c + 1)
    obtain ⟨n, hn, H, hH⟩ := frequently_atTop.mp h N
    have := hN n hn H
    omega
  · classical
    choose N hN using exists_cliqueSizes_add_le
    let P (n c : ℕ) := ∀ H : ThreeUniformHypergraph (Fin n), H.cliqueSizes.ncard + c ≤ n
    refine ⟨fun n => Nat.findGreatest (P n) n,
      tendsto_atTop.mpr fun c => eventually_atTop.mpr ⟨max (N c) c, fun n hn => ?_⟩,
      eventually_atTop.mpr ⟨N 0, fun n hn => ?_⟩⟩
    · exact Nat.le_findGreatest (le_of_max_le_right hn) (hN c n (le_of_max_le_left hn))
    · exact Nat.findGreatest_spec (P := P n) (Nat.zero_le n) (hN 0 n hn)
  · obtain ⟨G, hG⟩ := exists_le_ncard_maximalCliqueSizes n
    have hG : (n : ℝ) ≤ G.maximalCliqueSizes.ncard + Nat.log 2 n + 256 := by exact_mod_cast hG
    have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := Real.natLog_le_logb n 2
    exact ⟨G, by linarith⟩
  · have hG : (G.maximalCliqueSizes.ncard + Nat.clog 2 n : ℝ) ≤ n + 2 := by
      exact_mod_cast ncard_maximalCliqueSizes_add_clog_le G
    have hlog : Real.logb 2 n ≤ Nat.clog 2 n :=
      (Nat.le_ceil _).trans_eq (congrArg Nat.cast (Real.natCeil_logb_natCast 2 n))
    linarith

end MathlibExt.Combinatorics.ErdosProblem775Wanted
