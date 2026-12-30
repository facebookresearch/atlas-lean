/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.TreeWienerIndex
import Mathlib.Combinatorics.SimpleGraph.Star

/-! The three cuts of a four-vertex path contribute `3`, `4`, and `3`, not twice these values. -/

namespace SimpleGraph.TreeWienerTests

private def pathEdge (i : Fin 3) : Sym2 (Fin 4) := s(i.castSucc, i.succ)
private def cut (i : Fin 3) := (pathGraph 4).deleteEdges {pathEdge i}
private def left (i : Fin 3) (v : Fin 4) : Bool := decide (v.val ≤ i.val)

private instance (i : Fin 3) : DecidableRel (cut i).Adj := fun _ _ =>
  decidable_of_iff _ (deleteEdges_adj (G := pathGraph 4)).symm

private theorem cut_reachable (i : Fin 3) (u v : Fin 4) :
    (cut i).Reachable u v ↔ left i u = left i v := by
  have step : ∀ j x y, (cut j).Adj x y → left j x = left j y := by decide
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (step _ _ _ h).trans ih
  · intro eq
    have within : ∀ j x y, left j x = left j y → x = y ∨ (cut j).Adj x y ∨
        ∃ z, (cut j).Adj x z ∧ (cut j).Adj z y := by decide
    rcases within i u v eq with rfl | h | ⟨z, hx, hy⟩
    · rfl
    · exact h.reachable
    · exact hx.reachable.trans hy.reachable

private theorem cut_product (i : Fin 3) :
    (pathGraph 4).edgeCutProduct (pathEdge i) = if i = 1 then 4 else 3 := by
  classical
  have sides (x : Fin 4) : (Finset.univ.filter (fun v => (cut i).Reachable x v)) =
      Finset.univ.filter (fun v => left i x = left i v) :=
    Finset.filter_congr fun v _ => cut_reachable i x v
  change (Finset.univ.filter (fun v => (cut i).Reachable i.castSucc v)).card *
    (Finset.univ.filter (fun v => (cut i).Reachable i.succ v)).card = _
  rw [sides, sides]
  exact (by decide : ∀ j : Fin 3,
    (Finset.univ.filter (fun v => left j j.castSucc = left j v)).card *
      (Finset.univ.filter (fun v => left j j.succ = left j v)).card = if j = 1 then 4 else 3) i

-- The middle edge has two vertices on each side; the two terminal cuts have sides 1 and 3.
example : (pathGraph 4).edgeCutProduct s(2, 1) = 4 := by
  rw [Sym2.eq_swap]; exact cut_product 1

private theorem path4_cuts_total :
    (∑ e ∈ (pathGraph 4).edgeFinset, (pathGraph 4).edgeCutProduct e) = 10 := by
  have edges : (pathGraph 4).edgeFinset = {pathEdge 0, pathEdge 1, pathEdge 2} := by decide
  rw [edges, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    cut_product, cut_product, cut_product]; decide

example : (∑ p : Sym2 (Fin 4), (pathGraph 4).unorderedPairDist p) = 10 :=
  (isTree_pathGraph_add_one 3).wiener_eq_sum_edgeCutProduct.trans path4_cuts_total

example : (∑ p : Sym2 (Fin 1), (pathGraph 1).unorderedPairDist p) = 0 := by
  rw [(isTree_pathGraph_add_one 0).wiener_eq_sum_edgeCutProduct,
    show (pathGraph 1).edgeFinset = ∅ by decide, Finset.sum_empty]

-- A triangle loses no connectivity when a single edge is deleted. Counting separate
-- endpoint components there would be wrong: they coincide, and the product overcounts.
private abbrev tri : SimpleGraph (Fin 3) := ⊤
private abbrev remEdge (e : Sym2 (Fin 3)) := tri.deleteEdges {e}
private instance (e : Sym2 (Fin 3)) : DecidableRel (remEdge e).Adj := fun _ _ =>
  decidable_of_iff _ (deleteEdges_adj (G := tri)).symm

private theorem rem_connected (e : Sym2 (Fin 3)) (x y : Fin 3) : (remEdge e).Reachable x y := by
  have routes : ∀ f x y, x = y ∨ (remEdge f).Adj x y ∨
      ∃ z, (remEdge f).Adj x z ∧ (remEdge f).Adj z y := by decide
  rcases routes e x y with rfl | h | ⟨z, h, h'⟩
  · rfl
  · exact h.reachable
  · exact h.reachable.trans h'.reachable

private theorem tri_cut_product (e : Sym2 (Fin 3)) : tri.edgeCutProduct e = 9 := by
  classical
  obtain ⟨x, y⟩ := e
  change (Finset.univ.filter (fun z => (remEdge s(x, y)).Reachable x z)).card *
    (Finset.univ.filter (fun z => (remEdge s(x, y)).Reachable y z)).card = 9
  simp [rem_connected]

example : (∑ p : Sym2 (Fin 3), tri.unorderedPairDist p) = 3 ∧
    (∑ e ∈ tri.edgeFinset, tri.edgeCutProduct e) = 27 := by
  constructor
  · have cost (p : Sym2 (Fin 3)) : tri.unorderedPairDist p = if p.IsDiag then 0 else 1 := by
      obtain ⟨x, y⟩ := p
      change tri.dist x y = if s(x, y).IsDiag then 0 else 1
      by_cases h : x = y
      · subst y; simp
      · simp [h, dist_eq_one_iff_adj.mpr (show tri.Adj x y from h)]
    calc
      _ = ∑ p : Sym2 (Fin 3), (if p.IsDiag then 0 else 1 : ℕ) :=
        Finset.sum_congr rfl (fun p _ => cost p)
      _ = 3 := by decide
  · calc
      _ = ∑ _e ∈ tri.edgeFinset, 9 := Finset.sum_congr rfl (fun e _ => tri_cut_product e)
      _ = 27 := by decide

-- Compute the other four-vertex tree independently from its distances: three center–leaf
-- pairs at distance one and three leaf–leaf pairs at distance two.
private def starCost : Sym2 (Fin 4) → ℕ := Sym2.lift
  ⟨fun x y => if x = y then 0 else if x = 0 ∨ y = 0 then 1 else 2,
    by decide⟩

private theorem star_dist (p : Sym2 (Fin 4)) :
    (starGraph (0 : Fin 4)).unorderedPairDist p = starCost p := by
  obtain ⟨x, y⟩ := p
  change (starGraph (0 : Fin 4)).dist x y = if x = y then 0 else if x = 0 ∨ y = 0 then 1 else 2
  split_ifs with eq center
  · subst y; exact dist_self
  · exact dist_eq_one_iff_adj.mpr (starGraph_adj.mpr ⟨eq, center⟩)
  · have hx : x ≠ 0 := fun h => center (Or.inl h)
    have hy : y ≠ 0 := fun h => center (Or.inr h)
    have one : (starGraph (0 : Fin 4)).dist x 0 = 1 :=
      dist_eq_one_iff_adj.mpr (starGraph_center_adj' hx.symm)
    have one' : (starGraph (0 : Fin 4)).dist 0 y = 1 :=
      dist_eq_one_iff_adj.mpr (starGraph_center_adj hy.symm)
    have upper := (connected_starGraph (0 : Fin 4)).dist_triangle (u := x) (v := 0) (w := y)
    have lower := (connected_starGraph (0 : Fin 4)).one_lt_dist_of_ne_of_not_adj eq
      (fun adj => center (starGraph_adj.mp adj).2)
    omega

example : (∑ p : Sym2 (Fin 4), (starGraph (0 : Fin 4)).unorderedPairDist p) = 9 := by
  calc
    _ = ∑ p : Sym2 (Fin 4), starCost p := Finset.sum_congr rfl (fun p _ => star_dist p)
    _ = 9 := by decide

end SimpleGraph.TreeWienerTests
