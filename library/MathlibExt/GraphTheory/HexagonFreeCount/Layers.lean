/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HexagonFreeCount.Hexagon
public import MathlibExt.GraphTheory.HexagonFreeCount.Peeling

/-!
# Edge bounds on successive breadth-first layers

In a hexagon-free graph, if two distinct vertices at distance two from a root share a neighbor
at distance three, their parents must agree. Thus a four-edge path between the second and third
layers with both endpoints in the second layer would close through one parent, just as a path in
the first two layers closes at the root.
-/

public section

namespace MathlibExt.GraphTheory.HexagonFreeCount

open SimpleGraph Finset HexagonPeeling

variable {V : Type*} {G : SimpleGraph V} {o : V} {S T U : Finset V}

/-- **Path exclusion in a pair of layers.** Let $S,T$ be disjoint finite vertex sets in a
hexagon-free graph. If a vertex outside $T$ is adjacent to every element of $S$, there is no
simple alternating four-edge path from $S$ to $S$ through $T$. -/
theorem first_no_path (hG : (cycleGraph 6).Free G) (hT : o ∉ T) (hST : Disjoint S T)
    (hS : ∀ b ∈ S, G.Adj o b) : NoLeftPath G.Adj S T := by
  intro a b c l r ha hb hc hl hr hab hbc hac hlr hal hbl hbr hcr
  have hoS (v) (hv : v ∈ S) : o ≠ v := (hS v hv).ne
  have sep := disjoint_left.mp hST
  apply hG (hexagon (a := o) (b := a) (c := l) (d := b) (e := r) (f := c) ?_
    (hS _ ha) hal hbl.symm hbr hcr.symm (hS _ hc).symm)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
  grind

private theorem parents_eq (hG : (cycleGraph 6).Free G) (hT : o ∉ T) (hU : o ∉ U)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U)
    {p q x y z : V} (hp : p ∈ S) (hq : q ∈ S) (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ U)
    (hxy : x ≠ y) (hop : G.Adj o p) (hoq : G.Adj o q) (hpx : G.Adj p x) (hqy : G.Adj q y)
    (hxz : G.Adj x z) (hyz : G.Adj y z) : p = q := by
  by_contra hpq
  have st := disjoint_left.mp hST
  have su := disjoint_left.mp hSU
  have tu := disjoint_left.mp hTU
  have nop := hop.ne
  have noq := hoq.ne
  apply hG (hexagon (a := o) (b := p) (c := x) (d := z) (e := y) (f := q) ?_
    hop hpx hxz hyz.symm hqy.symm hoq.symm)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
  grind

private theorem second_no_path (hG : (cycleGraph 6).Free G) (hT : o ∉ T) (hU : o ∉ U)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U)
    (parent : ∀ a ∈ T, ∃ b ∈ S, G.Adj o b ∧ G.Adj b a) : NoLeftPath G.Adj T U := by
  intro a b c l r ha hb hc hl hr hab hbc hac hlr hal hbl hbr hcr
  obtain ⟨x, hx, hox, hxa⟩ := parent a ha
  obtain ⟨y, hy, hoy, hyb⟩ := parent b hb
  obtain ⟨z, hz, hoz, hzc⟩ := parent c hc
  obtain rfl := parents_eq hG hT hU hST hSU hTU hx hy ha hb hl hab hox hoy hxa hyb hal hbl
  obtain rfl := parents_eq hG hT hU hST hSU hTU hx hz hb hc hr hbc hox hoz hyb hzc hbr hcr
  have st := disjoint_left.mp hST
  have su := disjoint_left.mp hSU
  have tu := disjoint_left.mp hTU
  apply hG (hexagon (a := x) (b := a) (c := l) (d := b) (e := r) (f := c) ?_
    hxa hal hbl.symm hbr hcr.symm hzc.symm)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
  grind

/-- **Bounds between consecutive layers.** Let $S,T,U$ be pairwise disjoint finite vertex sets in
 a hexagon-free graph. Suppose a root outside $T,U$ is adjacent to every vertex of $S$, and every
 vertex of $T$ has a neighbor in $S$. Then there are at most $|S|+2|T|$ edges between $S$ and $T$
 and at most $|T|+2|U|$ edges between $T$ and $U$. -/
theorem layer_edge_bounds [DecidableRel G.Adj] (hG : (cycleGraph 6).Free G) (hT : o ∉ T)
    (hU : o ∉ U) (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U)
    (hS : ∀ b ∈ S, G.Adj o b) (hP : ∀ a ∈ T, ∃ b ∈ S, G.Adj b a) :
    (∑ b ∈ S, (T.bipartiteAbove G.Adj b).card) ≤ S.card + 2 * T.card ∧
    (∑ a ∈ T, (U.bipartiteAbove G.Adj a).card) ≤ T.card + 2 * U.card := by
  refine ⟨edge_bound _ _ (first_no_path hG hT hST hS), edge_bound _ _ ?_⟩
  apply second_no_path hG hT hU hST hSU hTU
  intro a ha
  obtain ⟨b, hb, hba⟩ := hP a ha
  exact ⟨b, hb, hS b hb, hba⟩

end MathlibExt.GraphTheory.HexagonFreeCount
