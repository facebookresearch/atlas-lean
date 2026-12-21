/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.GallaiEdmondsDeletion
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases

open SimpleGraph MathlibExt.Combinatorics.Matching MathlibExt.Combinatorics.Matching.GallaiEdmonds

namespace GallaiEdmondsDeletionTest

-- The path 0--1--2 and the isolated edge 3--4 have all three Gallai–Edmonds classes.
private abbrev V := Fin 5
private def G : SimpleGraph V where
  Adj x y := s(x, y) ∈ ({s(0, 1), s(1, 2), s(3, 4)} : Finset (Sym2 V))
  symm := ⟨fun x y h ↦ (Sym2.eq_swap (a := x) (b := y)) ▸ h⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel G.Adj := fun x y ↦ inferInstanceAs (Decidable
  (s(x, y) ∈ ({s(0, 1), s(1, 2), s(3, 4)} : Finset (Sym2 V))))

private theorem largest {N : G.Subgraph} (h : N.IsMatching) (n : N.edgeSet.ncard = 2) :
    IsMaximumMatching G N := by
  refine ⟨h, fun R hr ↦ ?_⟩
  have count := matching_verts_ncard_eq G hr
  have bound := Set.ncard_le_ncard (Set.subset_univ R.verts)
  rw [Set.ncard_univ, Nat.card_fin] at bound; omega

private theorem leaves (v : V) (hv : v = 0 ∨ v = 2) : v ∈ gallaiD G ∧ matchingNum G = 2 := by
  have make (a : V) (adj : G.Adj a 1) (hne : a ≠ v) (ha : a ≠ 3 ∧ a ≠ 4) :
      v ∈ gallaiD G ∧ matchingNum G = 2 := by
    let U := G.subgraphOfAdj adj
    let W := G.subgraphOfAdj (by decide : G.Adj 3 4)
    have dv : Disjoint U.support W.support := by
      rw [support_subgraphOfAdj, support_subgraphOfAdj, Set.disjoint_left]
      simp [ha, ne_comm] at *
    have m := (Subgraph.IsMatching.subgraphOfAdj adj).sup (Subgraph.IsMatching.subgraphOfAdj _) dv
    have sz : (U ⊔ W).edgeSet.ncard = 2 := by
      rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, edgeSet_subgraphOfAdj, Set.singleton_union,
        Set.ncard_pair]; intro he
      have hh : (1 : V) ∈ s(3, 4) := he ▸ Sym2.mem_mk_right a 1
      exact (by decide : (1 : V) ∉ s(3, 4)) hh
    have mx := largest m sz
    refine ⟨(mem_gallaiD G v).mpr ⟨U ⊔ W, mx, ?_⟩, mx.ncard_eq_matchingNum.symm.trans sz⟩
    rcases hv with rfl | rfl <;> simp_all [Subgraph.verts_sup, U, W, subgraphOfAdj_verts, ne_comm]
  rcases hv with rfl | rfl
  · exact make 2 (by decide) (by decide) (by decide)
  · exact make 0 (by decide) (by decide) (by decide)

private theorem essential {v : V} (hv : v = 1 ∨ v = 3 ∨ v = 4) : v ∉ gallaiD G := by
  rintro ⟨M, hm, hf⟩
  -- Once v is missed, all remaining matching edges would have to meet the same vertex.
  have check : ∀ u : V, u = 1 ∨ u = 3 ∨ u = 4 → ∃ z : V, ∀ x y,
      G.Adj x y → x ≠ u → y ≠ u → x = z ∨ y = z := by decide
  obtain ⟨z, hz⟩ := check v hv
  have incident {e : Sym2 V} (he : e ∈ M.edgeSet) : z ∈ e := by
    obtain ⟨x, y⟩ := e
    change M.Adj x y at he
    exact Sym2.mem_iff.mpr ((hz x y (M.adj_sub he) (fun eq ↦ hf (eq ▸ he.fst_mem))
      (fun eq ↦ hf (eq ▸ he.snd_mem))).imp Eq.symm Eq.symm)
  have one : M.edgeSet.ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    intro e he g hg
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp (incident he)
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp (incident hg)
    exact congrArg (fun w ↦ s(z, w)) (hm.1.eq_of_adj_left (show M.Adj z x from he) hg)
  rw [hm.ncard_eq_matchingNum, (leaves 0 (Or.inl rfl)).2] at one; omega

private theorem classD (v : V) : v ∈ gallaiD G ↔ v = 0 ∨ v = 2 := by
  constructor
  · intro h; by_contra hn; apply essential (v := v) _ h
    fin_cases v <;> simp_all
  · exact fun h ↦ (leaves _ h).1

example : gallaiD G = {0, 2} ∧ gallaiA G = {1} ∧ gallaiC G = {3, 4} := by
  have A (v : V) : v ∈ gallaiA G ↔ v = 1 := by
    rw [mem_gallaiA]; simp only [classD]; fin_cases v <;> decide
  exact ⟨Set.ext classD, Set.ext A, Set.ext (fun v ↦ by
    rw [mem_gallaiC, classD, A]; fin_cases v <;> decide)⟩

example (v : V) : matchingNum (G.induce {v}ᶜ) = if v = 0 ∨ v = 2 then 2 else 1 := by
  obtain ⟨d, drop, _⟩ := gallaiEdmonds_deletion_tests G v
  have size := (leaves 0 (Or.inl rfl)).2
  split
  · rename_i h; exact (d.mp ((classD v).mpr h)).trans size
  · rename_i h; have hn := drop.mp (mt (classD v).mp h)
    change matchingNum (G.induce {v}ᶜ) + 1 = matchingNum G at hn
    rw [size] at hn; exact Nat.add_right_cancel hn

-- 0 and 2 can each be missed, but not by one maximum matching. Missing both would leave
-- at most the single edge 3--4 (the former path center is isolated).
example : matchingNum (G.induce ({0, 2} : Set V)ᶜ) ≠ matchingNum G := by
  intro heq
  obtain ⟨M, hm, dis⟩ := (matchingNum_delete_set G ({0, 2} : Set V)).2.2.mp heq
  have left : (0 : V) ∉ M.verts := fun h ↦ Set.disjoint_left.mp dis h (by simp)
  have right : (2 : V) ∉ M.verts := fun h ↦ Set.disjoint_left.mp dis h (by simp)
  have hsz := matching_verts_ncard_eq G hm.1
  have sub : M.verts ⊆ ({1, 3, 4} : Set V) := by intro x h; fin_cases x <;> simp_all
  have hcard : ({1, 3, 4} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
  have := Set.ncard_le_ncard sub; rw [hm.ncard_eq_matchingNum, (leaves 0 (Or.inl rfl)).2] at hsz
  omega

-- When the graph has no edges, deletion cannot decrease its matching number. A subtraction
-- test in the natural numbers would incorrectly classify every vertex as essential.
example (v : Fin 3) : v ∈ gallaiD (⊥ : SimpleGraph (Fin 3)) ∧
    matchingNum ((⊥ : SimpleGraph (Fin 3)).induce {v}ᶜ) = 0 := by
  let H := (⊥ : SimpleGraph (Fin 3))
  obtain ⟨M, hm⟩ := exists_maximum_matching H
  have empty : M.edgeSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
    rintro ⟨x,y⟩ he; exact False.elim (M.adj_sub (M.mem_edgeSet.mp he)))
  have size : matchingNum H = 0 := by rw [← hm.ncard_eq_matchingNum, empty, Set.ncard_empty]
  have hd : v ∈ gallaiD H := (mem_gallaiD H v).mpr ⟨M,hm,fun h ↦ by
    obtain ⟨w,hw,_⟩ := hm.1 h; exact M.adj_sub hw⟩
  exact ⟨hd, ((gallaiEdmonds_deletion_tests H v).1.mp hd).trans size⟩

-- Force the edge 0--1 and require both 2 and 3 to be missed. Only vertex 4 remains available
-- to extend the matching, so the constrained optimum is one, not two.
example : let F := G.subgraphOfAdj (by decide : G.Adj 0 1)
    let S : Set V := {2, 3}
    IsGreatest {n : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ F ≤ M ∧ Disjoint M.verts S ∧
      M.edgeSet.ncard = n} 1 := by
  intro F S
  have hf : F.IsMatching := Subgraph.IsMatching.subgraphOfAdj _
  have dis : Disjoint F.verts S := by rw [subgraphOfAdj_verts, Set.disjoint_left]; decide
  have best := (matching_extension_optimum hf S dis).1
  let H := G.induce (F.verts ∪ S)ᶜ
  have only (x : ↥((F.verts ∪ S)ᶜ : Set V)) : (x : V) = 4 := by
    obtain ⟨x, hx⟩ := x; change x = 4
    fin_cases x <;> simp_all [F, S, subgraphOfAdj_verts]
  obtain ⟨P, hp⟩ := exists_maximum_matching H
  have empty : P.edgeSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
    rintro ⟨x, y⟩ h
    exact (P.adj_sub (P.mem_edgeSet.mp h)).ne (Subtype.ext ((only x).trans (only y).symm)))
  have hz : matchingNum H = 0 := by rw [← hp.ncard_eq_matchingNum, empty, Set.ncard_empty]
  change IsGreatest _ (F.edgeSet.ncard + matchingNum H) at best
  rw [hz, edgeSet_subgraphOfAdj, Set.ncard_singleton] at best; exact best

-- On the four-vertex path the middle edge is legal but cannot occur in a maximum matching.
-- Forcing it costs exactly one edge, attaining the extension-loss bound for one forced edge.
private abbrev path := pathGraph 4
private abbrev mid := path.subgraphOfAdj (by decide : path.Adj 1 2)

private theorem middleResidual : matchingNum (path.induce ({1, 2} : Set (Fin 4))ᶜ) = 0 := by
  let H := path.induce ({1, 2} : Set (Fin 4))ᶜ
  obtain ⟨R, hr⟩ := exists_maximum_matching H
  have no : ∀ x y : Fin 4, x ≠ 1 → x ≠ 2 → y ≠ 1 → y ≠ 2 → ¬path.Adj x y := by decide
  have empty : R.edgeSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
    rintro ⟨⟨x,hx⟩, ⟨y,hy⟩⟩ he
    have hx' : x ≠ 1 ∧ x ≠ 2 := by simpa using hx
    have hy' : y ≠ 1 ∧ y ≠ 2 := by simpa using hy
    exact no _ _ hx'.1 hx'.2 hy'.1 hy'.2 (R.adj_sub (R.mem_edgeSet.mp he)))
  rw [← hr.ncard_eq_matchingNum, empty, Set.ncard_empty]

example : (¬ ∃ M : path.Subgraph, IsMaximumMatching path M ∧ M.Adj 1 2) ∧
    IsGreatest {n : ℕ | ∃ M : path.Subgraph, M.IsMatching ∧ mid ≤ M ∧ M.edgeSet.ncard = n} 1 := by
  have hab : path.Adj 0 1 := by decide
  have hcd : path.Adj 2 3 := by decide
  let U := path.subgraphOfAdj hab
  let W := path.subgraphOfAdj hcd
  have dis : Disjoint U.support W.support := by
    rw [support_subgraphOfAdj, support_subgraphOfAdj, Set.disjoint_left]; decide
  have m := (Subgraph.IsMatching.subgraphOfAdj hab).sup (Subgraph.IsMatching.subgraphOfAdj hcd) dis
  have lower := ncard_le_matchingNum m
  rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, edgeSet_subgraphOfAdj, Set.singleton_union,
    Set.ncard_pair (by decide)] at lower
  constructor
  · intro h
    have eq := (maximum_edge_iff_pair_deletion (by decide : path.Adj 1 2)).1.mp h
    rw [middleResidual] at eq; omega
  · have result := (matching_extension_optimum
        (Subgraph.IsMatching.subgraphOfAdj (by decide : path.Adj 1 2)) ∅ (by simp)).1
    have same : mid.verts ∪ (∅ : Set (Fin 4)) = {1, 2} := by simp [mid, subgraphOfAdj_verts]
    have eq := congrArg (fun S : Set (Fin 4) ↦ matchingNum (path.induce Sᶜ)) same
    rw [eq, middleResidual, edgeSet_subgraphOfAdj, Set.ncard_singleton, Nat.add_zero] at result
    simpa using result

end GallaiEdmondsDeletionTest
