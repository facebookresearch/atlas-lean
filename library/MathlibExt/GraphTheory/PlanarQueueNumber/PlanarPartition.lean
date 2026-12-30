/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.RegionPartition
public import MathlibExt.GraphTheory.PlanarQueueNumber.OuterRegion

/-!
# A width-one partition of the enclosed planar graph

## References

* [V. Dujmović et al., *Planar Graphs Have Bounded Queue-Number*][dujmovic2020planarqueues].
-/

namespace PlanarQueueNumber.Geometry.Faces

open SimpleGraph Set

/-- **Width-one partition in the enclosing triangle.** In a finite, maximal crossing-free drawing
in general position, let a counterclockwise triangular cycle enclose all the other vertices, and
root a breadth-first tree at its first corner. Using the three corners as singleton boundary parts
gives a partition of layered width one whose quotient has bags of size at most nine.

Source: [V. Dujmović, G. Joret, P. Micek, P. Morin, T. Ueckerdt and D. R. Wood,
*Planar Graphs Have Bounded Queue-Number*
(arXiv:1904.04791v5, Theorems 11–12 and Lemma 13)][dujmovic2020planarqueues]. -/
public theorem enclosed_partition (V : Type) [Finite V] (H : SimpleGraph (V ⊕ Fin 3))
    (f : V ⊕ Fin 3 → ℝ × ℝ)
    (gp : GeneralPosition f) (hm : Maximal (fun K => CrossingFree K f) H)
    (ho : 0 < orient (f (.inr 0)) (f (.inr 1)) (f (.inr 2)))
    (hin : ∀ v, Inside (f ∘ Sum.inr) (f (.inl v)))
    (outer : ∀ i j : Fin 3, i ≠ j → H.Adj (.inr i) (.inr j)) (T : BFSParents H (.inr 0)) :
    Nonempty (PartitionBags H (fun x => H.dist x (.inr 0)) 8) := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  let c (i : Fin 3) : V ⊕ Fin 3 := .inr i
  let p : H.Walk (c 0) (c 0) := Walk.cons (outer 0 1 (by decide)) (Walk.cons (outer 1 2 (by decide))
    (Walk.cons (outer 2 0 (by decide)) Walk.nil))
  have cycle : p.IsCycle := by
    dsimp only [p]; rw [Walk.cons_isCycle_iff,Walk.cons_isPath_iff,Walk.cons_isPath_iff]
    simp [c]
  obtain ⟨whole,cut⟩ := whole_region gp hm ho hin outer
  have boundary : edgeCut (allCells H f) = p.toSubgraph.spanningCoe := by
    rw [cut]; ext x y
    change _ ↔ p.toSubgraph.Adj x y
    rw [Walk.adj_toSubgraph_iff_mem_edges]
    rcases x with x | i <;> rcases y with y | j <;>
      simp only [p, c, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
        or_false, Sym2.eq_iff, reduceCtorEq, Sum.inr.injEq, false_and, and_false, or_self,
        sum_adj, bot_adj, top_adj]
    fin_cases i <;> fin_cases j <;> norm_num
  have condition : BoundaryCondition T (allCells H f) id := by
    refine ⟨⟨_,p,cycle,boundary,?_⟩,fun x hx h => h.2 hx,fun x _ y _ _ h => h⟩
    refine ⟨[[c 0],[c 1],[c 2]],rfl,by change 3 ≤ 6; decide,?_⟩
    intro l hl
    rcases (show l = [c 0] ∨ l = [c 1] ∨ l = [c 2] by simpa using hl) with rfl | rfl | rfl <;>
      simp [ConstantOnWord]
  obtain ⟨P⟩ := region_partition gp hm T (fun _ ha => enclosing_root_boundary gp hm ho hin
    (outer 0 1 (by decide)) ha)
    (allCells H f) id (fun h => h rfl) condition
  rw [whole] at P
  have conn := connected_enclosed gp hm ho hin outer
  exact ⟨partitionOfFullRegion P (fun v => conn.preconnected.exists_adj_of_nontrivial v)⟩

end PlanarQueueNumber.Geometry.Faces
