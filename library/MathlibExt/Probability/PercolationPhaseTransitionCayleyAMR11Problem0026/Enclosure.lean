/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.PcUpperEnclosure
import MathlibExt.Combinatorics.SimpleGraph.SignedCycleBalance
import MathlibExt.Combinatorics.SimpleGraph.Lattice.ContourLinksExits
import Mathlib.Data.ZMod.Basic

/-!
# A cycle around a finite cluster

Sign the dual edges crossing the positive horizontal ray. On the boundary of a finite set
containing zero these signs cannot be differences of vertex labels. The resulting unbalanced
cycle meets both half-axes and therefore has a crossing within its length of the origin.
-/

open SimpleGraph StatMech StatMech.Lattice StatMech.Percolation

namespace MathlibExt.Probability.CayleyPhaseTransition

private def ray : Sym2 (Site 2) → Bool :=
  Sym2.lift ⟨fun x y => decide (x 0 = y 0 ∧ 0 ≤ x 0 ∧
    (x 1 = -1 ∧ y 1 = 0 ∨ x 1 = 0 ∧ y 1 = -1)), by
      intro x y
      simp only [decide_eq_decide]
      omega⟩

private theorem cancelFlux (D : Set (Site 2)) (hd : D.Finite) (e : Site 2)
    (F : Site 2 → ZMod 2) (hf : ∀ x, (x ∈ D ↔ x + e ∉ D) → F x = 0) :
    ∑ x ∈ hd.toFinset, (F x - F (x - e)) = 0 := by
  classical
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  let S := hd.toFinset
  calc
    ∑ x ∈ S, F x = ∑ x ∈ S.filter (fun x => x + e ∈ D), F x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx h => hf x ?_
      simp only [S, Set.Finite.mem_toFinset, Finset.mem_filter] at hx h
      exact iff_of_true hx (fun hy => h ⟨hx, hy⟩)
    _ = ∑ x ∈ S.filter (fun x => x - e ∈ D), F (x - e) := by
      apply Finset.sum_nbij' (· + e) (· - e) <;> simp [S, and_comm]
    _ = ∑ x ∈ S, F (x - e) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx h => hf (x-e) ?_
      simp only [S, Set.Finite.mem_toFinset, Finset.mem_filter] at hx h
      rw [sub_add_cancel]
      exact iff_of_false (fun hy => h ⟨hx, hy⟩) (not_not.mpr hx)

private theorem noLabelling (D : Set (Site 2)) (hd : D.Finite) (h : origin 2 ∈ D) :
    ¬ ∃ b : Site 2 → Bool, ∀ ⦃x y⦄, (faceBoundaryGraph D).Adj x y →
      ray s(x, y) = (b x ^^ b y) := by
  classical
  rintro ⟨b, hb⟩
  let i : Site 2 := ![1, 0]
  let j : Site 2 := ![0, 1]
  let u (x : Site 2) : ZMod 2 := if b x then 1 else 0
  let R (x : Site 2) : ZMod 2 := if 0 ≤ x 0 ∧ x 1 = 0 then 1 else 0
  let F (x : Site 2) := u x - u (x-j) + R x
  let H (x : Site 2) := u x - u (x-i)
  have repr (x : Site 2) : x = ![x 0, x 1] := by funext k; fin_cases k <;> rfl
  have hor (a c : ℤ) : (![a,c] : Site 2) + i = ![a+1,c] := by
    funext k; fin_cases k <;> simp [i]
  have ver (a c : ℤ) : (![a,c] : Site 2) + j = ![a,c+1] := by
    funext k; fin_cases k <;> simp [j]
  have hor' (a c : ℤ) : (![a,c] : Site 2) - i = ![a-1,c] := by
    funext k; fin_cases k <;> simp [i]
  have ver' (a c : ℤ) : (![a,c] : Site 2) - j = ![a,c-1] := by
    funext k; fin_cases k <;> simp [j]
  have diff (a c : Bool) : (if a then (1 : ZMod 2) else 0) - (if c then 1 else 0) +
      (if a ^^ c then 1 else 0) = 0 := by cases a <;> cases c <;> decide
  have hF := cancelFlux D hd i F (by
    intro x; rw [repr x, hor]
    intro h'
    have he := hb (faceBoundaryGraph_adj_vert D _ _ h')
    change decide (x 0 = x 0 ∧ 0 ≤ x 0 ∧ (x 1 = -1 ∧ x 1 - 1 = 0 ∨ x 1 = 0 ∧ x 1 - 1 = -1))
      = (b ![x 0, x 1] ^^ b ![x 0, x 1 - 1]) at he
    unfold F u R
    rw [ver']
    change (if b ![x 0, x 1] then (1 : ZMod 2) else 0) -
      (if b ![x 0, x 1 - 1] then 1 else 0) + (if 0 ≤ x 0 ∧ x 1 = 0 then 1 else 0) = 0
    have herr : (x 0 = x 0 ∧ 0 ≤ x 0 ∧ (x 1 = -1 ∧ x 1 - 1 = 0 ∨ x 1 = 0 ∧ x 1 - 1 = -1)) ↔
        (0 ≤ x 0 ∧ x 1 = 0) := by omega
    have hs : decide (0 ≤ x 0 ∧ x 1 = 0) = (b ![x 0, x 1] ^^ b ![x 0, x 1 - 1]) :=
      (decide_eq_decide.mpr herr.symm).trans he
    simpa only [← hs, decide_eq_true_eq] using diff (b ![x 0, x 1]) (b ![x 0, x 1 - 1]))
  have hH := cancelFlux D hd j H (by
    intro x; rw [repr x, ver]
    intro h'
    have he := hb (faceBoundaryGraph_adj_horiz D _ _ h')
    have hfalse : ray s((![x 0, x 1] : Site 2), ![x 0 - 1, x 1]) = false := by
      change decide (x 0 = x 0 - 1 ∧ 0 ≤ x 0 ∧ (x 1 = -1 ∧ x 1 = 0 ∨ x 1 = 0 ∧ x 1 = -1))
        = false
      exact decide_eq_false (by omega)
    rw [hfalse] at he
    unfold H u
    rw [hor']
    simpa only [← he, Bool.false_eq_true, ite_false, add_zero] using
      diff (b ![x 0, x 1]) (b ![x 0 - 1, x 1]))
  have hdiff (x : Site 2) : F x - F (x-i) = H x - H (x-j) + if x = origin 2 then 1 else 0 := by
    have hr : R x - R (x-i) = if x = origin 2 then 1 else 0 := by
      have he : x = origin 2 ↔ x 0 = 0 ∧ x 1 = 0 := by
        constructor
        · rintro rfl; exact ⟨rfl, rfl⟩
        · rintro ⟨ha, hc⟩
          funext k
          fin_cases k <;> assumption
      unfold R
      simp only [Pi.sub_apply, he, i, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      split_ifs <;> first | omega | simp
    unfold F H
    rw [sub_right_comm x i j, ← hr]
    abel
  simp_rw [hdiff] at hF
  rw [Finset.sum_add_distrib, hH, zero_add, Finset.sum_ite_eq',
    ite_eq_left (hd.mem_toFinset.mpr h)] at hF
  exact one_ne_zero hF

private theorem rotateCrossing (D : Set (Site 2)) {x : Site 2}
    (c : (faceBoundaryGraph D).Walk x x) (hc : c.IsCycle) (ho : Odd (c.edges.countP ray)) :
    ∃ (u : Site 2) (w : (faceBoundaryGraph D).Walk u u), w.IsCycle ∧ u ∈ anchorFinset w.length := by
  have hy : ∃ b ∈ c.support, b 0 < 0 := by
    by_contra! hall
    have hside (d : (faceBoundaryGraph D).Dart) (hd : d ∈ c.darts) :
        ray d.edge = (decide (d.fst 1 < 0) ^^ decide (d.snd 1 < 0)) := by
      have hm : s(d.fst, d.snd) ∈ c.edges := List.mem_map_of_mem hd
      have hf := hall _ (c.fst_mem_support_of_mem_edges hm)
      have ha := faceBoundaryGraph_le D d.adj
      rw [hypercubicLattice_adj, Fin.sum_univ_two] at ha
      change decide (d.fst 0 = d.snd 0 ∧ 0 ≤ d.fst 0 ∧
        (d.fst 1 = -1 ∧ d.snd 1 = 0 ∨ d.fst 1 = 0 ∧ d.snd 1 = -1)) = _
      by_cases h : d.fst 1 < 0 <;> by_cases k : d.snd 1 < 0 <;> simp [h, k] <;> omega
    exact (Nat.not_even_iff_odd.mpr ho) ((Walk.even_countP_iff_of_forall_mem_darts ray
      (side := fun b => decide (b 1 < 0)) c hside).mpr rfl)
  obtain ⟨b, hb, hb'⟩ := hy
  obtain ⟨⟨u, v⟩, huv, hr⟩ := List.countP_pos_iff.mp ho.pos
  change decide (u 0 = v 0 ∧ 0 ≤ u 0 ∧ (u 1 = -1 ∧ v 1 = 0 ∨ u 1 = 0 ∧ v 1 = -1)) = true at hr
  rw [decide_eq_true_eq] at hr
  have hu := c.fst_mem_support_of_mem_edges huv
  refine ⟨u, c.rotate u hu, hc.rotate hu, ?_⟩
  have hlen := closedWalk_length_ge_two_l1dist (faceBoundaryGraph_le D) (c.rotate u hu)
    ((c.mem_support_rotate_iff u hu).mpr hb)
  rw [l1dist, Fin.sum_univ_two] at hlen
  have hlt : (u 0).toNat ∈ Finset.range (c.rotate u hu).length := Finset.mem_range.mpr (by omega)
  have hu' : (![u 0, u 1] : Site 2) = u := by funext i; fin_cases i <;> rfl
  rw [anchorFinset, Finset.mem_union]
  rcases hr.2.2 with h | h
  · exact Or.inr (Finset.mem_image.mpr ⟨_, hlt, by rw [Int.toNat_of_nonneg hr.2.1, ← h.1, hu']⟩)
  · exact Or.inl (Finset.mem_image.mpr ⟨_, hlt, by rw [Int.toNat_of_nonneg hr.2.1, ← h.1, hu']⟩)

public theorem squareEnclosure : PcAnchoredEnclosure := by
  intro ω hd
  have h := noLabelling _ hd (self_mem_cluster ω (origin 2))
  rw [SimpleGraph.exists_side_iff_forall_isCycle_even] at h
  push Not at h
  obtain ⟨x, c, hc, ho⟩ := h
  exact rotateCrossing _ c hc ho

end MathlibExt.Probability.CayleyPhaseTransition
