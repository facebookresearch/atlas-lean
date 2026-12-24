/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphPartitioningDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.IntervalCases

/-!
# SAT reduces to GRAPH PARTITIONING

This module proves `satDec_polyManyOneRed_graphPartitioning`: SAT reduces to GRAPH PARTITIONING.

Source: derived here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphPartitioning

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

-- The construction. A PARTITION instance, a list of natural numbers, keeps its nonzero items
-- `a₀, …, a_{n-1}`, of total `S`. For an even `S > 0` they become the vertices of a complete
-- graph with weights `aᵢ`, the edge `{i, j}` has length `aᵢ aⱼ`, the block bound is `K = S / 2`
-- and the cut bound is `J = K²`. Twice the cut plus the sum over the vertices of `aᵢ` times the
-- weight of the block of `i` is `S²`, so blocks of weight at most `K` and a cut of at most `K²`
-- force the block of every vertex to weigh exactly `K`.

-- The nonzero items of a PARTITION instance.
private def items (as : List ℕ) : List ℕ := as.filter (· ≠ 0)

-- Every pair of positions `i < j`, with the product of their items as its length.
private def pairEdges (bs : List ℕ) : List (ℕ × ℕ × ℕ) :=
  bs.zipIdx.flatMap fun p => bs.zipIdx.flatMap fun q =>
    if decide (p.2 < q.2) then [(p.2, q.2, p.1 * q.1)] else []

-- A malformed instance: its block bound is `0`.
private def noInstance : GraphPartitioningInstance := (0, [], [], 0, 0)

-- The instance of the nonzero items: a fixed yes-instance for the total `0`, the malformed
-- instance for an odd total.
private def toGraph (bs : List ℕ) : GraphPartitioningInstance :=
  if decide (bs.sum = 0) then (1, [1], [], 1, 1)
  else if decide (bs.sum % 2 = 1) then noInstance
  else (bs.length, bs, pairEdges bs, bs.sum / 2, bs.sum / 2 * (bs.sum / 2))

-- The reduction on bit strings.
private def reduce (x : List Bool) : List Bool :=
  bitEncode (Option.elim (bitDecode (α := List ℕ) x) noInstance fun as => toGraph (items as))

/-! ### Polynomial time -/

-- The binary length of a running sum stays within the length of the encoded start and list.
private theorem size_foldl_le_encode (c : ℕ) (l : List ℕ) :
    (l.foldl (· + ·) c).size ≤ (bitEncode (c, l)).length := by
  induction l generalizing c with
  | nil =>
    simp only [List.foldl_nil, PolyRaw.encode_prod, PolyRaw.encode_nil, List.length_append,
      length_delimit, BinaryNatEncoding.length_bitEncode, List.length_nil]
    omega
  | cons a l ih =>
    -- `c + a < 2 ^ size c + 2 ^ size a ≤ 2 ^ (size c + size a)` when `c` and `a` are positive.
    have hadd : (c + a).size ≤ c.size + a.size := by
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      rw [Nat.size_le, pow_add]
      have h₁ := Nat.lt_size_self c
      have h₂ := Nat.lt_size_self a
      calc c + a < 2 ^ c.size + 2 ^ a.size := by omega
        _ ≤ 2 ^ c.size * 2 ^ a.size :=
          Nat.add_le_mul (Nat.le_self_pow (Nat.size_pos.mpr hc).ne' 2)
            (Nat.le_self_pow (Nat.size_pos.mpr ha).ne' 2)
    have h := ih (c + a)
    simp only [List.foldl_cons, PolyRaw.encode_prod, PolyRaw.encode_cons, List.length_append,
      length_delimit, BinaryNatEncoding.length_bitEncode] at h ⊢
    omega

private theorem polySum : PolyRaw fun l : List ℕ => l.sum := by
  have hadd : PolyRaw fun p : ℕ × ℕ => p.1 + p.2 := BinaryNatArith.natAdd_raw
  have h := PolyRaw.foldl hadd Polynomial.X fun c l => by
    simpa using size_foldl_le_encode c l
  exact (PolyRaw.comp (PolyRaw.pair (PolyRaw.const 0) PolyRaw.id) h).congr fun l => by
    simp [List.sum_eq_foldl]

private theorem polyItems : PolyRaw items := by
  have hz := PolyRaw.comp (PolyRaw.pair (PolyRaw.snd (α := List ℕ) (β := ℕ)) (PolyRaw.const 0))
    PolyRaw.natEq
  exact (PolyRaw.listFlatMap (h := fun as : List ℕ => as)
    (f := fun _ a => if decide (a = 0) then [] else [a]) PolyRaw.id
    (PolyRaw.ite hz PolyRaw.nil (PolyRaw.singleton PolyRaw.snd))).congr fun as => by
      induction as with
      | nil => rfl
      | cons a as ih =>
        rw [List.flatMap_cons, ih]
        simp only [items, List.filter_cons]
        by_cases ha : a = 0 <;> simp [ha]

private theorem polyPairEdges : PolyRaw pairEdges := by
  have hmul : PolyRaw fun p : ℕ × ℕ => p.1 * p.2 := BinaryNatArith.natMul_raw
  have h22 : PolyRaw fun s : List ℕ × (ℕ × ℕ) => s.2.2 := PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have h21 : PolyRaw fun s : List ℕ × (ℕ × ℕ) => s.2.1 := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hi : PolyRaw fun r : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.2.2 :=
    PolyRaw.comp (f := fun r : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => r.1) PolyRaw.fst h22
  have hj : PolyRaw fun r : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => r.2.2 :=
    PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have ha : PolyRaw fun r : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.2.1 :=
    PolyRaw.comp (f := fun r : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => r.1) PolyRaw.fst h21
  have hb : PolyRaw fun r : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => r.2.1 :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hcell : PolyRaw fun r : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) =>
      if decide (r.1.2.2 < r.2.2) then [(r.1.2.2, r.2.2, r.1.2.1 * r.2.1)] else [] :=
    PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hi hj) PolyRaw.natLt)
      (PolyRaw.singleton
        (PolyRaw.pair hi (PolyRaw.pair hj (PolyRaw.comp (PolyRaw.pair ha hb) hmul))))
      PolyRaw.nil
  have hrow : PolyRaw fun s : List ℕ × (ℕ × ℕ) => s.1.zipIdx.flatMap fun q =>
      if decide (s.2.2 < q.2) then [(s.2.2, q.2, s.2.1 * q.1)] else [] :=
    PolyRaw.listFlatMap (h := fun s : List ℕ × (ℕ × ℕ) => s.1.zipIdx)
      (f := fun s q => if decide (s.2.2 < q.2) then [(s.2.2, q.2, s.2.1 * q.1)] else [])
      (PolyRaw.comp PolyRaw.fst PolyRaw.zipIdx) hcell
  exact PolyRaw.listFlatMap (h := fun bs : List ℕ => bs.zipIdx)
    (f := fun bs p => bs.zipIdx.flatMap fun q =>
      if decide (p.2 < q.2) then [(p.2, q.2, p.1 * q.1)] else [])
    PolyRaw.zipIdx hrow

private theorem polyToGraph : PolyRaw toGraph := by
  have hdiv : PolyRaw fun p : ℕ × ℕ => p.1 / p.2 := BinaryNatArith.natDiv_raw
  have hmod : PolyRaw fun p : ℕ × ℕ => p.1 % p.2 := BinaryNatArith.natMod_raw
  have hmul : PolyRaw fun p : ℕ × ℕ => p.1 * p.2 := BinaryNatArith.natMul_raw
  have hK : PolyRaw fun bs : List ℕ => bs.sum / 2 :=
    PolyRaw.comp (PolyRaw.pair polySum (PolyRaw.const 2)) hdiv
  have h0 : PolyRaw fun bs : List ℕ => decide (bs.sum = 0) :=
    PolyRaw.comp (PolyRaw.pair polySum (PolyRaw.const 0)) PolyRaw.natEq
  have h1 : PolyRaw fun bs : List ℕ => decide (bs.sum % 2 = 1) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp (PolyRaw.pair polySum (PolyRaw.const 2)) hmod)
      (PolyRaw.const 1)) PolyRaw.natEq
  exact PolyRaw.ite h0 (PolyRaw.const _) (PolyRaw.ite h1 (PolyRaw.const _)
    (PolyRaw.pair PolyRaw.length (PolyRaw.pair PolyRaw.id (PolyRaw.pair polyPairEdges
      (PolyRaw.pair hK (PolyRaw.comp (PolyRaw.pair hK hK) hmul))))))

private theorem polyReduce : IsPolyTime reduce :=
  (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
    (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat)
    (PolyRaw.comp polyItems polyToGraph) noInstance).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-! ### Sums over positions -/

-- Reading a list position by position gives back the list, and its sum.
private theorem range_getD (bs : List ℕ) :
    (List.range bs.length).map (fun i => bs.getD i 0) = bs ∧
      ∑ i ∈ Finset.range bs.length, bs.getD i 0 = bs.sum := by
  have h : (List.range bs.length).map (fun i => bs.getD i 0) = bs :=
    List.ext_getElem (by simp) fun i _ h₂ => by simp [List.getElem?_eq_getElem h₂]
  refine ⟨h, ?_⟩
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range, h]

private theorem pairEdges_eq (bs : List ℕ) :
    pairEdges bs = (List.range bs.length).flatMap fun i => (List.range bs.length).flatMap fun j =>
      if decide (i < j) then [(i, j, bs.getD i 0 * bs.getD j 0)] else [] := by
  have hz : bs.zipIdx = (List.range bs.length).map fun i => (bs.getD i 0, i) :=
    List.ext_getElem (by simp) fun i h₁ _ => by
      have h : i < bs.length := by simpa using h₁
      simp [List.getElem_zipIdx, List.getElem?_eq_getElem h]
  simp only [pairEdges, hz, List.flatMap_map]

-- The total length of the cut edges, as a sum over pairs of positions.
private theorem cut_eq (bs : List ℕ) (c : ℕ → ℕ) :
    (((pairEdges bs).filter fun e => decide (c e.1 ≠ c e.2.1)).map fun e => e.2.2).sum =
      ∑ i ∈ Finset.range bs.length, ∑ j ∈ Finset.range bs.length,
        if i < j ∧ c i ≠ c j then bs.getD i 0 * bs.getD j 0 else 0 := by
  have hsum : ∀ g : ℕ → ℕ, ((List.range bs.length).map g).sum = ∑ i ∈ Finset.range bs.length, g i :=
    fun g => by rw [← List.sum_toFinset g List.nodup_range, List.toFinset_range]
  rw [pairEdges_eq, List.filter_flatMap, List.map_flatMap, List.flatMap_def, List.sum_flatten,
    List.map_map, ← hsum]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, List.filter_flatMap, List.map_flatMap, List.flatMap_def,
    List.sum_flatten, List.map_map, ← hsum]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  by_cases h : i < j <;> by_cases h' : c i = c j <;> simp [h, h']

private theorem two_mul_cut (n : ℕ) (w c : ℕ → ℕ) :
    2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (if i < j ∧ c i ≠ c j then w i * w j else 0) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if c i ≠ c j then w i * w j else 0 := by
  have hsplit : ∀ i j, (if c i ≠ c j then w i * w j else 0) =
      (if i < j ∧ c i ≠ c j then w i * w j else 0) +
        (if j < i ∧ c j ≠ c i then w j * w i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp
    · simp [h, h.not_gt, ne_comm, mul_comm]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i ∧ c j ≠ c i then w j * w i else 0)]
  ring

-- The weight of the block labelled `b`.
private def block (bs : List ℕ) (c : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ v ∈ (Finset.range bs.length).filter (fun v => c v = b), bs.getD v 0

private theorem sum_other_add_block (bs : List ℕ) (c : ℕ → ℕ) (i : ℕ) :
    (∑ j ∈ Finset.range bs.length, if c i ≠ c j then bs.getD j 0 else 0) + block bs c (c i) =
      bs.sum := by
  rw [block, Finset.sum_filter, ← Finset.sum_add_distrib, ← (range_getD bs).2]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : c j = c i
  · simp [h]
  · simp [h, Ne.symm h]

-- Twice the cut plus the sum of the items weighted by their blocks is the square of the total.
private theorem two_mul_cut_add (bs : List ℕ) (c : ℕ → ℕ) :
    2 * (∑ i ∈ Finset.range bs.length, ∑ j ∈ Finset.range bs.length,
        if i < j ∧ c i ≠ c j then bs.getD i 0 * bs.getD j 0 else 0) +
      ∑ i ∈ Finset.range bs.length, bs.getD i 0 * block bs c (c i) = bs.sum * bs.sum := by
  rw [two_mul_cut]
  have h : ∀ i, (∑ j ∈ Finset.range bs.length,
      if c i ≠ c j then bs.getD i 0 * bs.getD j 0 else 0) =
        bs.getD i 0 * ∑ j ∈ Finset.range bs.length, if c i ≠ c j then bs.getD j 0 else 0 := by
    intro i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  simp_rw [h, ← Finset.sum_add_distrib, ← mul_add, sum_other_add_block, ← Finset.sum_mul,
    (range_getD bs).2]

/-! ### Correctness -/

private theorem sum_items (as : List ℕ) : (items as).sum = as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [items, List.filter_cons]
    split_ifs with h
    · rw [List.sum_cons, List.sum_cons, ← ih, items]
    · rw [List.sum_cons, show a = 0 by simpa using h, zero_add, ← ih, items]

private theorem pos_of_mem_items {as : List ℕ} {x : ℕ} (h : x ∈ items as) : 0 < x := by
  simp only [items, List.mem_filter, decide_eq_true_eq] at h
  exact Nat.pos_of_ne_zero h.2

-- A sublist of `l` is the list of the items of `l` at some set of positions.
private theorem exists_positions {t l : List ℕ} (h : t.Sublist l) :
    ∃ A : Finset ℕ, A ⊆ Finset.range l.length ∧ ∑ i ∈ A, l.getD i 0 = t.sum := by
  induction h with
  | slnil => exact ⟨∅, Finset.empty_subset _, by simp⟩
  | cons a _ ih =>
    obtain ⟨A, hA, hs⟩ := ih
    refine ⟨A.image (· + 1), fun i hi => ?_, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have := Finset.mem_range.mp (hA hj)
      simpa using this
    · rw [Finset.sum_image fun i _ j _ h => by simpa using h]
      simpa using hs
  | cons_cons a _ ih =>
    obtain ⟨A, hA, hs⟩ := ih
    refine ⟨insert 0 (A.image (· + 1)), fun i hi => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · simp
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        have := Finset.mem_range.mp (hA hj)
        simpa using this
    · rw [Finset.sum_insert (by simp), Finset.sum_image fun i _ j _ h => by simpa using h]
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons, hs]

private theorem feasible_iff (as : List ℕ) (h0 : (items as).sum ≠ 0)
    (h2 : (items as).sum % 2 = 0) :
    GraphPartitioningFeasible (toGraph (items as)) ↔ Partition.PartitionFeasible as := by
  set bs := items as with hbs
  have hpos : ∀ x ∈ bs, 0 < x := fun x hx => pos_of_mem_items hx
  obtain ⟨K, hK⟩ : ∃ K, bs.sum = 2 * K := ⟨bs.sum / 2, by omega⟩
  have hdiv : bs.sum / 2 = K := by omega
  have hgraph : toGraph bs = (bs.length, bs, pairEdges bs, K, K * K) := by
    simp [toGraph, h0, show bs.sum % 2 ≠ 1 by omega, hdiv]
  have hSS : bs.sum * bs.sum = 4 * (K * K) := by rw [hK]; ring
  have hSK : ∑ i ∈ Finset.range bs.length, bs.getD i 0 * K = 2 * (K * K) := by
    rw [← Finset.sum_mul, (range_getD bs).2, hK]; ring
  rw [hgraph]
  simp only [GraphPartitioningFeasible]
  constructor
  · rintro ⟨c, hblock, hcut⟩
    rw [cut_eq] at hcut
    have hid := two_mul_cut_add bs c
    have hle : ∀ i ∈ Finset.range bs.length,
        bs.getD i 0 * block bs c (c i) ≤ bs.getD i 0 * K :=
      fun i _ => Nat.mul_le_mul_left _ (hblock (c i))
    have hT := Finset.sum_le_sum hle
    rw [hSK] at hT
    rw [hSS] at hid
    have heq : ∑ i ∈ Finset.range bs.length, bs.getD i 0 * block bs c (c i) =
        ∑ i ∈ Finset.range bs.length, bs.getD i 0 * K := by
      rw [hSK]; omega
    have hn : 0 < bs.length := List.length_pos_of_ne_nil fun h => h0 (by rw [h]; rfl)
    have h0' := (Finset.sum_eq_sum_iff_of_le hle).mp heq 0 (Finset.mem_range.mpr hn)
    have hw : 0 < bs.getD 0 0 := by
      rw [List.getD_eq_getElem _ _ hn]
      exact hpos _ (List.getElem_mem hn)
    have hblock0 : block bs c (c 0) = K := Nat.eq_of_mul_eq_mul_left hw h0'
    refine ⟨((List.range bs.length).filter fun v => decide (c v = c 0)).map
      (fun i => bs.getD i 0), ?_, ?_⟩
    · have h := (List.filter_sublist (l := List.range bs.length)
        (p := fun v => decide (c v = c 0))).map (fun i => bs.getD i 0)
      rw [(range_getD bs).1] at h
      exact h.trans List.filter_sublist
    · rw [← List.sum_toFinset _ (List.nodup_range.filter _), List.toFinset_filter,
        List.toFinset_range]
      simp only [decide_eq_true_eq]
      rw [← block, hblock0, ← sum_items, ← hbs, hK]
      ring
  · rintro ⟨s, hs, hsum⟩
    have hts : (s.filter (· ≠ 0)).Sublist bs := hs.filter _
    have htsum : (s.filter (· ≠ 0)).sum = K := by
      have := sum_items s
      simp only [items] at this
      rw [this]
      rw [← sum_items as, ← hbs] at hsum
      omega
    obtain ⟨A, hA, hAsum⟩ := exists_positions hts
    rw [htsum] at hAsum
    let c : ℕ → ℕ := fun i => if i ∈ A then 0 else 1
    have hrest : ∑ v ∈ (Finset.range bs.length).filter (fun v => v ∉ A), bs.getD v 0 = K := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.range bs.length) (fun v => v ∈ A)
        (fun v => bs.getD v 0)
      rw [(range_getD bs).2, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA, hAsum]
        at this
      omega
    have hblock0 : block bs c 0 = K := by
      rw [block, ← hAsum]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, c]
      constructor
      · rintro ⟨-, h⟩
        by_contra hv
        simp [hv] at h
      · intro hv
        exact ⟨Finset.mem_range.mp (hA hv), by simp [hv]⟩
    have hblock1 : block bs c 1 = K := by
      rw [block, ← hrest]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, c]
      by_cases hv : v ∈ A <;> simp [hv]
    have hblock2 : ∀ b, 2 ≤ b → block bs c b = 0 := fun b hb =>
      Finset.sum_eq_zero fun v hv => by
        exfalso
        simp only [Finset.mem_filter, c] at hv
        split_ifs at hv <;> omega
    have hblockc : ∀ i, block bs c (c i) = K := fun i => by
      by_cases hi : i ∈ A
      · simpa [c, hi] using hblock0
      · simpa [c, hi] using hblock1
    refine ⟨c, fun b => ?_, ?_⟩
    · change block bs c b ≤ K
      rcases Nat.lt_or_ge b 2 with hb | hb
      · interval_cases b <;> omega
      · rw [hblock2 b hb]
        exact Nat.zero_le _
    · rw [cut_eq]
      have hid := two_mul_cut_add bs c
      have hT : ∑ i ∈ Finset.range bs.length, bs.getD i 0 * block bs c (c i) = 2 * (K * K) := by
        rw [← hSK]
        exact Finset.sum_congr rfl fun i _ => by rw [hblockc]
      rw [hT, hSS] at hid
      omega

-- The pairs of positions joined by an edge.
private theorem pairs_eq (bs : List ℕ) :
    (pairEdges bs).map (fun e => (e.1, e.2.1)) = (List.range bs.length).flatMap fun i =>
      (List.range bs.length).flatMap fun j => if decide (i < j) then [(i, j)] else [] := by
  rw [pairEdges_eq, List.map_flatMap]
  congr 1
  funext i
  rw [List.map_flatMap]
  congr 1
  funext j
  split_ifs <;> simp

private theorem mem_pairs {bs : List ℕ} {i j : ℕ} :
    (i, j) ∈ (pairEdges bs).map (fun e => (e.1, e.2.1)) ↔ i < j ∧ j < bs.length := by
  rw [pairs_eq]
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i', -, j', hj', h⟩
    split_ifs at h with hlt
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simpa using hlt, hj'⟩
    · simp at h
  · rintro ⟨hij, hj⟩
    exact ⟨i, by omega, j, hj, by simp [hij]⟩

private theorem mem_pairEdges {bs : List ℕ} {e : ℕ × ℕ × ℕ} (he : e ∈ pairEdges bs) :
    e.1 < e.2.1 ∧ e.2.1 < bs.length ∧ e.2.2 = bs.getD e.1 0 * bs.getD e.2.1 0 := by
  rw [pairEdges_eq] at he
  simp only [List.mem_flatMap, List.mem_range] at he
  obtain ⟨i, -, j, hj, he⟩ := he
  split_ifs at he with h
  · simp only [List.mem_singleton] at he
    subst he
    exact ⟨by simpa using h, hj, rfl⟩
  · simp at he

private theorem wellFormed_main (bs : List ℕ) (hpos : ∀ x ∈ bs, 0 < x) {K : ℕ} (hK : 0 < K) :
    WellFormed (bs.length, bs, pairEdges bs, K, K * K) := by
  have hw : ∀ i < bs.length, 0 < bs.getD i 0 := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]
    exact hpos _ (List.getElem_mem hi)
  refine ⟨rfl, hpos, ?_, fun e he => ?_, hK, Nat.mul_pos hK hK⟩
  · rw [pairs_eq]
    refine List.nodup_flatMap.mpr ⟨fun i _ => List.nodup_flatMap.mpr
      ⟨fun j _ => by split_ifs <;> simp, ?_⟩, ?_⟩
    · refine List.nodup_range.imp fun {j j'} hjj' => List.disjoint_left.mpr fun p hp hp' => ?_
      split_ifs at hp hp' <;> simp_all
    · refine List.nodup_range.imp fun {i i'} hii' => List.disjoint_left.mpr fun p hp hp' => ?_
      simp only [List.mem_flatMap] at hp hp'
      obtain ⟨j, -, hj⟩ := hp
      obtain ⟨j', -, hj'⟩ := hp'
      split_ifs at hj hj' <;> simp_all
  · obtain ⟨hij, hj, hl⟩ := mem_pairEdges he
    refine ⟨by omega, hj, by omega, ?_, fun h => ?_⟩
    · rw [hl]
      exact Nat.mul_pos (hw _ (by omega)) (hw _ hj)
    · have := (mem_pairs.mp h).1
      omega

private theorem key (as : List ℕ) :
    (WellFormed (toGraph (items as)) ∧ GraphPartitioningFeasible (toGraph (items as))) ↔
      Partition.PartitionFeasible as := by
  by_cases h0 : (items as).sum = 0
  · have hg : toGraph (items as) = (1, [1], [], 1, 1) := by simp [toGraph, h0]
    refine iff_of_true ⟨by rw [hg]; unfold WellFormed; decide, ?_⟩
      ⟨[], List.nil_sublist _, by rw [← sum_items as, h0]; rfl⟩
    rw [hg]
    refine ⟨fun _ => 0, fun b => ?_, by simp⟩
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · simp [hb.symm]
  by_cases h1 : (items as).sum % 2 = 1
  · have hg : toGraph (items as) = noInstance := by simp [toGraph, h0, h1]
    refine iff_of_false (fun h => ?_) ?_
    · rw [hg] at h
      exact absurd h.1.2.2.2.2.1 (by simp [noInstance])
    · rintro ⟨s, -, hsum⟩
      rw [← sum_items as] at hsum
      omega
  have h2 : (items as).sum % 2 = 0 := by omega
  rw [← feasible_iff as h0 h2]
  refine and_iff_right_of_imp fun _ => ?_
  obtain ⟨K, hK⟩ : ∃ K, (items as).sum = 2 * K := ⟨(items as).sum / 2, by omega⟩
  have hg : toGraph (items as) = ((items as).length, items as, pairEdges (items as), K, K * K) := by
    simp [toGraph, h0, h1, show (items as).sum / 2 = K by omega]
  rw [hg]
  exact wellFormed_main _ (fun x hx => pos_of_mem_items hx) (by omega)

private theorem dec_eq (x : List Bool) :
    Partition.partitionDec x = graphPartitioningDec (reduce x) := by
  have hrep : ∀ y : GraphPartitioningInstance, graphPartitioningDec (bitEncode y) = true ↔
      WellFormed y ∧ GraphPartitioningFeasible y := fun y => by
    simp [graphPartitioningDec]
  rw [Bool.eq_iff_iff, reduce, hrep]
  unfold Partition.partitionDec
  cases hx : bitDecode (α := List ℕ) x with
  | none => simp [noInstance, WellFormed]
  | some as =>
    simp only [Option.elim_some, decide_eq_true_eq]
    exact (key as).symm

/-- **SAT reduces to GRAPH PARTITIONING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Hyafil and Rivest (1973), Theorem on p. 3 and its proof, pp.
3-5, a polynomial-time transformation from satisfiability with exactly three literals per clause to
the unit-weight case (blocks of at most $r$ vertices and at most $w$ cut edges, for given integers
$r$ and $w$), with the weighted version following a fortiori (p. 3). The reduction from SAT composes
this with the reduction to three literals per clause that Hyafil and Rivest attribute to Karp (p.
4); this composition is derived. -/
public theorem satDec_polyManyOneRed_graphPartitioning :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphPartitioningDec :=
  (Partition.partition_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.1).trans
    ⟨reduce, polyReduce, dec_eq⟩

end MetaMathlibExt.Complexity.NPComplete.GraphPartitioning
