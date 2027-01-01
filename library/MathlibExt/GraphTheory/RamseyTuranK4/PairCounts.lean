/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.RamseyTuranK4.RegularTriples

/-!
# Edge counts between two vertex sets

In a graph with no four-clique, vertices joined to more than half of a target set,
with an allowance for the independence number, form an independent set.
-/

open Finset SimpleGraph

namespace MathlibExt.GraphTheory.RamseyTuranK4

variable {V : Type*} [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem adj_degree_sum_le (hG : G.CliqueFree 4) {x y : V} (hxy : G.Adj x y)
    (t : Finset V) : #{z ∈ t | G.Adj x z} + #{z ∈ t | G.Adj y z} ≤ #t + G.indepNum := by
  classical
  let A := t.filter (G.Adj x)
  let B := t.filter (G.Adj y)
  have hu : A ∪ B ⊆ t := union_subset (filter_subset _ _) (filter_subset _ _)
  have hi : G.IsIndepSet (↑(A ∩ B) : Set V) := by
    intro a ha b hb
    have hmem {v} (hv : v ∈ A ∩ B) : v ∈ G.commonNeighbors x y :=
      ⟨(mem_filter.mp (mem_inter.mp hv).1).2, (mem_filter.mp (mem_inter.mp hv).2).2⟩
    exact isIndepSet_commonNeighbors hG hxy (hmem ha) (hmem hb)
  change #A + #B ≤ _
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card hu) hi.card_le_indepNum

/-- **Density bound between two sets in a four-clique-free graph.** If a finite graph has
independence number $a$ and no four-clique, then the number $e(S,T)$ of ordered adjacent
pairs from $S$ to $T$ satisfies $2e(S,T)\le |S||T|+a(|S|+2|T|)$, even when the sets overlap. -/
public theorem two_mul_interedges_le (hG : G.CliqueFree 4) (s t : Finset V) :
    2 * #(G.interedges s t) ≤ #s * #t + G.indepNum * (#s + 2 * #t) := by
  classical
  let deg (x : V) := #{z ∈ t | G.Adj x z}
  let high := s.filter fun x ↦ #t + G.indepNum < 2 * deg x
  have hind : G.IsIndepSet (high : Set V) := by
    intro x hx y hy _ hxy
    have hx' : #t + G.indepNum < 2 * deg x := (mem_filter.mp hx).2
    have hy' : #t + G.indepNum < 2 * deg y := (mem_filter.mp hy).2
    have hp : deg x + deg y ≤ #t + G.indepNum := adj_degree_sum_le hG hxy t
    omega
  have bound (x : V) (hx : x ∈ s) : 2 * deg x ≤ #t + G.indepNum +
      (if x ∈ high then 2 * #t else 0) := by
    split_ifs with h
    · have hd : deg x ≤ #t := card_filter_le _ _
      omega
    · simp only [high, mem_filter, hx, true_and, not_lt] at h
      omega
  have he : #(G.interedges s t) ≤ ∑ x ∈ s, deg x := by
    rw [show G.interedges s t = Rel.interedges G.Adj s t from rfl, Rel.interedges_eq_biUnion]
    exact card_biUnion_le.trans_eq (by simp [deg])
  calc
    _ ≤ 2 * ∑ x ∈ s, deg x := Nat.mul_le_mul_left 2 he
    _ = ∑ x ∈ s, 2 * deg x := mul_sum ..
    _ ≤ _ := sum_le_sum bound
    _ = #s * (#t + G.indepNum) + #high * (2 * #t) := by
      rw [sum_add_distrib, ← sum_filter]
      have hsub : high ⊆ s := filter_subset _ _
      simp [filter_mem_eq_inter, inter_eq_right.mpr hsub]
    _ ≤ _ := by
      have h := Nat.mul_le_mul_right (2 * #t) hind.card_le_indepNum
      calc _ ≤ #s * (#t + G.indepNum) + G.indepNum * (2 * #t) := Nat.add_le_add_left h _
           _ = _ := by ring

end MathlibExt.GraphTheory.RamseyTuranK4
