/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A counterexample to Erdős Problem 608

For each `t ≥ 10`, use consecutive blocks of sizes `4t`, `3t`, `4t`, and `9t` on `20t`
vertices. Join consecutive blocks completely and make the last block a clique. This graph
has more than `(20t)²/4` edges. A closed walk of length five cannot use an edge between
the first two blocks: this is checked on the four block labels, allowing a loop at the
last label. The remaining edges number fewer than `(2/9)(20t)²`. This proves the refutation
at arbitrarily large orders without optimizing the block sizes.

## References

* Andrzej Grzesik, Ping Hu, and Jan Volec, *Minimum number of edges that occur in odd
  cycles*, J. Combin. Theory Ser. B 137 (2019), 65–103, Construction 2 and Figure 2.
  https://doi.org/10.1016/j.jctb.2018.12.003
* The preceding article attributes the four-block pattern to Zoltán Füredi and Zeinab
  Maleki, *A proof and a counterexample for a conjecture of Erdős concerning the minimum
  number of edges on odd cycles*, cited there as in preparation. We use the same edge
  pattern with rational block proportions.

Source: T. F. Bloom, Erdős Problems, Problem #608, https://www.erdosproblems.com/608 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006950 (`EP-608`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

namespace MathlibExt.GraphTheory.PentagonEdgesAboveTuranErdosProblem608Wanted

open Finset SimpleGraph

@[expose] public section

open Classical in
/-- The number of edges of `G` that lie on some cycle of length `5`. -/
noncomputable def pentagonEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (G.edgeFinset.filter fun e =>
    ∃ (v : Fin n) (w : G.Walk v v), w.IsCycle ∧ w.length = 5 ∧ e ∈ w.edges).card

/-- Erdős Problem 608, for all large `n`: every graph with `n` vertices and more than `n²/4` edges
has at least `(2/9) n²` edges lying on a `5`-cycle. -/
def pentagonEdgesAboveTuran : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n), (n : ℝ) ^ 2 / 4 < G.edgeSet.ncard →
    (2 / 9 : ℝ) * n ^ 2 ≤ pentagonEdgeCount G

end

public section

private def blockOf (t : ℕ) (v : Fin (20 * t)) : Fin 4 :=
  if v.val < 4 * t then 0 else if v.val < 7 * t then 1 else if v.val < 11 * t then 2 else 3

private def blockRel (keepAB : Bool) (i j : Fin 4) : Prop :=
  ((i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) ∧ keepAB = true) ∨
    (i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3 ∨ i = 3 ∧ j = 2) ∨
    (i = 3 ∧ j = 3)

private instance (keepAB : Bool) : DecidableRel (blockRel keepAB) := fun i j => by
  unfold blockRel
  infer_instance

/-- **Four-block Füredi–Maleki graph.** On `20t` vertices, take consecutive blocks of sizes
`4t`, `3t`, `4t`, and `9t`. Join blocks 2 and 3 and blocks 3 and 4 completely, and put a
clique on block 4. Join blocks 1 and 2 completely if `keepAB` is true. -/
def furediMalekiGraph (t : ℕ) (keepAB : Bool) : SimpleGraph (Fin (20 * t)) where
  Adj u v := u ≠ v ∧ blockRel keepAB (blockOf t u) (blockOf t v)
  symm := ⟨by
    rintro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    have hsymm : ∀ b : Bool, ∀ i j : Fin 4, blockRel b i j → blockRel b j i := by
      decide +kernel
    exact hsymm _ _ _ h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[no_expose] instance (t : ℕ) (keepAB : Bool) : DecidableRel (furediMalekiGraph t keepAB).Adj :=
  fun u v => by
    unfold furediMalekiGraph
    dsimp
    infer_instance

/-- **Neighbour indices in the four-block graph.** The neighbours of a vertex are precisely
all the vertices in the blocks joined to its block, and, for a vertex in block 4, all the
other vertices in block 4 itself. -/
theorem furediMalekiGraph_neighbor_indices (t : ℕ) (keepAB : Bool) (v : Fin (20 * t)) :
    ((furediMalekiGraph t keepAB).neighborFinset v).map Fin.valEmbedding =
      if v.val < 4 * t then (if keepAB then Ico (4 * t) (7 * t) else ∅)
      else if v.val < 7 * t then
        (if keepAB then Ico 0 (4 * t) ∪ Ico (7 * t) (11 * t) else Ico (7 * t) (11 * t))
      else if v.val < 11 * t then Ico (4 * t) (7 * t) ∪ Ico (11 * t) (20 * t)
      else Ico (7 * t) (11 * t) ∪ (Ico (11 * t) (20 * t)).erase v.val := by
  ext i
  have hmem : i ∈ ((furediMalekiGraph t keepAB).neighborFinset v).map Fin.valEmbedding ↔
      ∃ hi : i < 20 * t, (furediMalekiGraph t keepAB).Adj v ⟨i, hi⟩ := by
    constructor
    · rintro h
      obtain ⟨w, hw, rfl⟩ := mem_map.mp h
      exact ⟨w.isLt, (mem_neighborFinset _ _ _).mp hw⟩
    · rintro ⟨hi, h⟩
      exact mem_map.mpr ⟨⟨i, hi⟩, (mem_neighborFinset _ _ _).mpr h, rfl⟩
  rw [hmem]
  by_cases hi : i < 20 * t
  · rw [show (∃ h : i < 20 * t, (furediMalekiGraph t keepAB).Adj v ⟨i, h⟩) ↔
        (furediMalekiGraph t keepAB).Adj v ⟨i, hi⟩ from
        ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩]
    change (v ≠ (⟨i, hi⟩ : Fin (20 * t)) ∧ blockRel keepAB (blockOf t v)
      (blockOf t ⟨i, hi⟩)) ↔ _
    cases keepAB <;> simp only [blockOf, ne_eq, Fin.ext_iff] <;> split_ifs <;>
      simp_all [blockRel, mem_Ico, mem_union, mem_erase] <;> omega
  · simp only [hi, IsEmpty.exists_iff, false_iff]
    cases keepAB <;> split_ifs <;> simp [mem_Ico, mem_union, mem_erase] <;> omega

private def blockSize (t : ℕ) (i : Fin 4) : ℕ :=
  if i = 0 then 4 * t else if i = 1 then 3 * t else if i = 2 then 4 * t else 9 * t

private def blockDegree (t : ℕ) (keepAB : Bool) (i : Fin 4) : ℕ :=
  if i = 0 then (if keepAB then 3 * t else 0)
  else if i = 1 then (if keepAB then 8 * t else 4 * t)
  else if i = 2 then 12 * t else 4 * t + (9 * t - 1)

private theorem card_filter_val_interval {m a b : ℕ} (hb : b ≤ m) :
    (univ.filter fun v : Fin m => a ≤ v.val ∧ v.val < b).card = b - a := by
  rw [← Nat.card_Ico, ← card_map (f := (Fin.valEmbedding : Fin m ↪ ℕ))]
  congr 1
  ext j
  simp only [mem_map, mem_filter, mem_univ, true_and, mem_Ico]
  constructor
  · rintro ⟨⟨v, hv⟩, hv', rfl⟩
    exact hv'
  · rintro hj
    exact ⟨⟨j, hj.2.trans_le hb⟩, hj, rfl⟩

private theorem card_block_fiber (t : ℕ) (i : Fin 4) :
    (univ.filter fun v => blockOf t v = i).card = blockSize t i := by
  have reduce (a b k : ℕ) (hb : b ≤ 20 * t) (hk : b - a = k)
      (h : ∀ v : Fin (20 * t), blockOf t v = i ↔ a ≤ v.val ∧ v.val < b) :
      (univ.filter fun v => blockOf t v = i).card = k := by
    simpa only [h, hk] using (card_filter_val_interval (m := 20 * t) (a := a) (b := b) hb)
  fin_cases i
  · apply reduce 0 (4 * t) _ (by omega) (by simp [blockSize])
    intro v
    simp only [blockOf]
    split_ifs <;> simp_all
  · apply reduce (4 * t) (7 * t) _ (by omega) (by simp [blockSize]; omega)
    intro v
    simp only [blockOf]
    split_ifs <;> simp_all
  · apply reduce (7 * t) (11 * t) _ (by omega) (by simp [blockSize]; omega)
    intro v
    simp only [blockOf]
    split_ifs <;> simp_all
    omega
  · apply reduce (11 * t) (20 * t) _ (by omega) (by simp [blockSize]; omega)
    intro v
    have hv := v.isLt
    simp only [blockOf]
    split_ifs <;> simp_all <;> omega

private theorem degree_block (t : ℕ) (keepAB : Bool) (v : Fin (20 * t)) :
    (furediMalekiGraph t keepAB).degree v = blockDegree t keepAB (blockOf t v) := by
  rw [← card_neighborFinset_eq_degree, ← card_map (f := Fin.valEmbedding),
    furediMalekiGraph_neighbor_indices]
  have hd₁ : Disjoint (Ico 0 (4 * t)) (Ico (7 * t) (11 * t)) := by
    rw [Finset.disjoint_left]
    simp only [mem_Ico]
    omega
  have hd₂ : Disjoint (Ico (4 * t) (7 * t)) (Ico (11 * t) (20 * t)) := by
    rw [Finset.disjoint_left]
    simp only [mem_Ico]
    omega
  have hd₃ : Disjoint (Ico (7 * t) (11 * t)) ((Ico (11 * t) (20 * t)).erase v.val) := by
    rw [Finset.disjoint_left]
    simp only [mem_Ico, mem_erase]
    omega
  have hv := v.isLt
  by_cases hA : v.val < 4 * t
  · simp only [blockOf, hA, ↓reduceIte]
    cases keepAB
    · simp [blockDegree]
    · simp [blockDegree]
      omega
  by_cases hB : v.val < 7 * t
  · simp only [blockOf, hA, hB, ↓reduceIte]
    cases keepAB
    · simp [blockDegree]
      omega
    · simp only [↓reduceIte, card_union_of_disjoint hd₁, Nat.card_Ico, blockDegree]
      simp
      omega
  by_cases hC : v.val < 11 * t
  · simp only [blockOf, hA, hB, hC, ↓reduceIte, card_union_of_disjoint hd₂, Nat.card_Ico]
    simp [blockDegree]
    omega
  · have hm : v.val ∈ Ico (11 * t) (20 * t) := mem_Ico.mpr ⟨by omega, hv⟩
    simp only [blockOf, hA, hB, hC, ↓reduceIte, card_union_of_disjoint hd₃, card_erase_of_mem hm,
      Nat.card_Ico]
    simp [blockDegree]
    omega

private theorem double_edge_count (t : ℕ) (keepAB : Bool) :
    2 * (furediMalekiGraph t keepAB).edgeFinset.card =
      2 * ((if keepAB then 60 else 48) * t ^ 2) + (9 * t) * (9 * t - 1) := by
  rw [← sum_degrees_eq_twice_card_edges]
  simp_rw [degree_block]
  rw [← Finset.sum_fiberwise' univ (blockOf t) (blockDegree t keepAB)]
  simp only [sum_const, nsmul_eq_mul, card_block_fiber]
  cases keepAB <;> simp [Fin.sum_univ_succ, blockSize, blockDegree] <;> ring

/-- **Number of edges in the four-block graph.** Consecutive block pairs contribute
`60t²` edges with the first pair included and `48t²` otherwise. The clique adds
`(9t).choose 2` edges in either case. -/
theorem furediMalekiGraph_card_edgeFinset (t : ℕ) (keepAB : Bool) :
    (furediMalekiGraph t keepAB).edgeFinset.card =
      (if keepAB then 60 else 48) * t ^ 2 + (9 * t).choose 2 := by
  have h := double_edge_count t keepAB
  have hc (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
    simpa only [Nat.factorial_two, Nat.descFactorial_succ n 1, Nat.descFactorial_one,
      Nat.mul_comm (n - 1) n] using (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
  rw [← hc] at h
  omega

-- Only the block labels matter: a closed walk of length five cannot traverse AB.
set_option maxRecDepth 16384 in
private theorem closed_five_without_first_pair :
    ∀ f : Fin 6 → Fin 4, f 0 = f 5 →
      (∀ i : Fin 5, blockRel true (f i.castSucc) (f i.succ)) →
      ∀ i : Fin 5, blockRel false (f i.castSucc) (f i.succ) := by
  decide +kernel

private theorem walk_edge_mem_without_first_pair {t : ℕ} {v : Fin (20 * t)}
    (w : (furediMalekiGraph t true).Walk v v) (hlen : w.length = 5) {e : Sym2 (Fin (20 * t))}
    (he : e ∈ w.edges) : e ∈ (furediMalekiGraph t false).edgeFinset := by
  revert he
  refine e.inductionOn ?_
  intro a b he
  obtain ⟨j, hj, heq⟩ := w.mk_mem_edges_iff_exists.mp he
  rw [← heq]
  let f (i : Fin 6) := blockOf t (w.getVert i.val)
  have hclosed : f 0 = f 5 := by
    change blockOf t (w.getVert 0) = blockOf t (w.getVert 5)
    rw [w.getVert_zero, ← hlen, w.getVert_length]
  have hstep (i : Fin 5) : blockRel true (f i.castSucc) (f i.succ) :=
    (w.adj_getVert_succ (by simpa only [hlen] using i.isLt : i.val < w.length)).2
  rw [mem_edgeFinset, mem_edgeSet]
  exact ⟨(w.adj_getVert_succ hj).ne,
    closed_five_without_first_pair f hclosed hstep ⟨j, by simpa only [hlen] using hj⟩⟩

/-- **Pentagon edges in the four-block graph.** Every edge on a pentagon in the full graph
remains after the edges between blocks 1 and 2 are deleted, so the remaining edge count
bounds the number of pentagon edges from above. -/
theorem pentagonEdgeCount_furediMalekiGraph_le (t : ℕ) :
    pentagonEdgeCount (furediMalekiGraph t true) ≤
      (furediMalekiGraph t false).edgeFinset.card := by
  classical
  unfold pentagonEdgeCount
  apply card_le_card
  intro e he
  obtain ⟨_, w, _, hlen, hw⟩ := (mem_filter.mp he).2
  exact walk_edge_mem_without_first_pair w hlen hw

private theorem double_edge_count_real (t : ℕ) (ht : 1 ≤ t) (keepAB : Bool) :
    2 * ((furediMalekiGraph t keepAB).edgeFinset.card : ℝ) =
      2 * (if keepAB then 60 else 48) * (t : ℝ) ^ 2 + 9 * t * (9 * t - 1) := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (double_edge_count t keepAB)
  have h₁ : 1 ≤ 9 * t := by omega
  cases keepAB <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    push_cast [Nat.cast_sub h₁] at h <;> linarith

/-- **Negation of Erdős Problem 608 for all large n, as a statement.** For arbitrarily large orders,
there is a graph with more than `n²/4` edges and strictly fewer than `(2/9) n²` edges on pentagons.

Source: A. Grzesik, P. Hu and J. Volec, Minimum number of edges that occur in odd cycles,
J. Combin. Theory Ser. B (2019), 65-103, Construction 2 and Figure 2. -/
public theorem pentagonEdgesAboveTuran_refuted : ¬ pentagonEdgesAboveTuran := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  let t := N + 10
  have ht : 10 ≤ t := by omega
  have hNt : N ≤ 20 * t := by omega
  have htR : (10 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < (t : ℝ) * ((t : ℝ) - 9) := mul_pos (by linarith) (by linarith)
  have hgt : ((20 * t : ℕ) : ℝ) ^ 2 / 4 < (furediMalekiGraph t true).edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← edgeFinset_card]
    have hfull := double_edge_count_real t (by omega) true
    push_cast
    norm_num at hfull
    nlinarith
  have hlarge := hN _ hNt _ hgt
  have hrem := double_edge_count_real t (by omega) false
  have hupper : (pentagonEdgeCount (furediMalekiGraph t true) : ℝ) ≤
      ((furediMalekiGraph t false).edgeFinset.card : ℝ) := by
    exact_mod_cast pentagonEdgeCount_furediMalekiGraph_le t
  push_cast at hlarge
  norm_num at hrem
  nlinarith [sq_nonneg (t : ℝ)]

end

end MathlibExt.GraphTheory.PentagonEdgesAboveTuranErdosProblem608Wanted
