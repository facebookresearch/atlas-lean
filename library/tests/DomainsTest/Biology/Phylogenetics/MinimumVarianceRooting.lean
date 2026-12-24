/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.MinimumVarianceRooting

/-!
# Tests for minimum-variance rooting

The star with centre $0$ and three leaves $1, 2, 3$ on edges of lengths $1$, $1$ and $2$:

* the point at distance $1/2$ from the centre on the longest edge is at distance $3/2$ from every
  leaf; it is a balance point and a local minimum-variance point, and the global minimum-variance
  points are the points equal to it;
* at the centre the distances are $1, 1, 2$, the variance is $2/9$, and the centre is not a local
  minimum-variance point;
* the quadratic variance on the longest edge, $\frac{8}{9} x^2 - \frac{8}{9} x + \frac{2}{9}$,
  gives the value $0$ at $x = 1/2$, and a local minimum-variance point inside that edge is at
  $x = 1/2$;
* rooted at the centre, the point the MinVar rooting algorithm finds is the point at distance $1/2$
  on the longest edge, and some memory satisfies the output specification
  `MetricTree.MinVarOutputs`.

On the same star with all three edges of length $1$, the centre, a vertex, is a balance point, and
the global minimum-variance points are the points equal to it.
-/

section

open Domains.Biology.Phylogenetics.MinimumVarianceRooting

namespace DomainsTest.Biology.Phylogenetics.MinimumVarianceRooting

-- The path length between two vertices of a tree with edge lengths.
local notation "vdist " T:max z:max v:max =>
  WantedExt.Biology.CommunityDistanceWanted.cost (MetricTree.G T) (MetricTree.isTree T)
    (MetricTree.len T) z v

/-- The star on the vertices $0, 1, 2, 3$ with centre $0$. -/
def starGraph : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b ↦ a = 0 ∧ b ≠ 0

instance instDecidableRelStarGraphAdj : DecidableRel starGraph.Adj := fun a b ↦ by
  unfold starGraph
  infer_instance

theorem starGraph_adj (a b : Fin 4) : starGraph.Adj a b ↔ a ≠ b ∧ (a = 0 ∨ b = 0) := by
  simp only [starGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact ⟨hne, Or.inl h⟩
    · exact ⟨hne, Or.inr h⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, Or.inl ⟨h, fun hb ↦ hne (h.trans hb.symm)⟩⟩
    · exact ⟨hne, Or.inr ⟨h, fun ha ↦ hne (ha.trans h.symm)⟩⟩

theorem starGraph_isTree : starGraph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.Connected.mk fun u v ↦ ?_, ?_⟩
  · have h0 : ∀ w : Fin 4, starGraph.Reachable w 0 := fun w ↦ by
      by_cases hw : w = 0
      · rw [hw]
      · exact ((starGraph_adj w 0).mpr ⟨hw, Or.inr rfl⟩).reachable
    exact (h0 u).trans (h0 v).symm
  · simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [← SimpleGraph.edgeFinset_card]
    decide +kernel

theorem starGraph_degree_succ (i : Fin 3) : starGraph.degree i.succ = 1 := by
  fin_cases i <;> decide +kernel

theorem starGraph_degree_zero : starGraph.degree 0 = 3 := by decide +kernel

/-- The leaves $1, 2, 3$ of the star, labelled by $0, 1, 2$. -/
def starLeaf : Fin 3 ≃ {v : Fin 4 // starGraph.degree v = 1} where
  toFun i := ⟨i.succ, starGraph_degree_succ i⟩
  invFun v := v.1.pred fun h ↦ by
    have := v.2
    rw [h, starGraph_degree_zero] at this
    exact absurd this (by norm_num)
  left_inv i := by simp
  right_inv v := by simp

/-- The edge lengths: $2$ on the edge $\{0, 3\}$ and $1$ elsewhere. -/
noncomputable def starLen (e : Sym2 (Fin 4)) : ℝ := if e = s(0, 3) then 2 else 1

/-- The star with leaf edges of lengths $1$, $1$ and $2$. -/
noncomputable abbrev star : MetricTree (Fin 3) where
  V := Fin 4
  G := starGraph
  isTree := starGraph_isTree
  len := starLen
  len_pos e _ := by unfold starLen; split_ifs <;> norm_num
  leaf := starLeaf

theorem adj_zero (v : Fin 4) (hv : v ≠ 0) : star.G.Adj 0 v :=
  (starGraph_adj 0 v).mpr ⟨hv.symm, Or.inl rfl⟩

/-- The point at distance $1/2$ from the centre on the edge to leaf $3$. -/
noncomputable def balancePoint : Point star :=
  ⟨0, 3, adj_zero 3 (by decide), 1 / 2, by norm_num, by
    change (1 : ℝ) / 2 ≤ starLen s(0, 3)
    simp [starLen]
    norm_num⟩

/-- The centre of the star, as a point. -/
noncomputable def centre : Point star :=
  ⟨0, 1, adj_zero 1 (by decide), 0, le_rfl, (star.len_pos_of_adj (adj_zero 1 (by decide))).le⟩

theorem vdist_leaf_centre :
    vdist star 1 0 = 1 ∧ vdist star 2 0 = 1 ∧ vdist star 3 0 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [star.vdist_adj (adj_zero 1 (by decide)).symm]
    change starLen s(1, 0) = 1
    simp [starLen]
  · rw [star.vdist_adj (adj_zero 2 (by decide)).symm]
    change starLen s(2, 0) = 1
    simp [starLen]
  · rw [star.vdist_adj (adj_zero 3 (by decide)).symm]
    change starLen s(3, 0) = 2
    simp [starLen, Sym2.eq_swap]

theorem vdist_to_three : vdist star 1 3 = 3 ∧ vdist star 2 3 = 3 ∧ vdist star 3 3 = 0 := by
  have hP1 : ((SimpleGraph.Walk.cons (adj_zero 1 (by decide)).symm
      (SimpleGraph.Walk.cons (adj_zero 3 (by decide)) SimpleGraph.Walk.nil)) :
        star.G.Walk 1 3).IsPath := by
    simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, SimpleGraph.Walk.IsPath.nil, true_and]
    decide
  have hP2 : ((SimpleGraph.Walk.cons (adj_zero 2 (by decide)).symm
      (SimpleGraph.Walk.cons (adj_zero 3 (by decide)) SimpleGraph.Walk.nil)) :
        star.G.Walk 2 3).IsPath := by
    simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, SimpleGraph.Walk.IsPath.nil, true_and]
    decide
  refine ⟨?_, ?_, Domains.Biology.Phylogenetics.CommunityDistance.cost_self _ _ _ 3⟩
  · rw [star.vdist_eq _ hP1]
    change starLen s(1, 0) + (starLen s(0, 3) + 0) = 3
    simp [starLen]
    norm_num
  · rw [star.vdist_eq _ hP2]
    change starLen s(2, 0) + (starLen s(0, 3) + 0) = 3
    simp [starLen]
    norm_num

/-- Every leaf is at distance $3/2$ from the balance point. -/
theorem leafDist_balancePoint (i : Fin 3) : star.leafDist balancePoint i = 3 / 2 := by
  obtain ⟨h1, h2, h3⟩ := vdist_leaf_centre
  obtain ⟨g1, g2, g3⟩ := vdist_to_three
  have hl : star.len s(0, 3) = 2 := by change starLen s(0, 3) = 2; simp [starLen]
  rw [MetricTree.leafDist_def, MetricTree.dist_def, MetricTree.toPoint_def]
  fin_cases i
  · change min (vdist star 1 0 + 1 / 2) (vdist star 1 3 + (star.len s(0, 3) - 1 / 2)) = 3 / 2
    rw [h1, g1, hl]; norm_num
  · change min (vdist star 2 0 + 1 / 2) (vdist star 2 3 + (star.len s(0, 3) - 1 / 2)) = 3 / 2
    rw [h2, g2, hl]; norm_num
  · change min (vdist star 3 0 + 1 / 2) (vdist star 3 3 + (star.len s(0, 3) - 1 / 2)) = 3 / 2
    rw [h3, g3, hl]; norm_num

/-- The point at distance $1/2$ from the centre on the longest edge is a balance point ... -/
theorem isBalanced_balancePoint : star.IsBalanced balancePoint :=
  (star.isBalanced_iff_same_of_ultrametric (fun i j ↦ by
    rw [leafDist_balancePoint, leafDist_balancePoint]) balancePoint).mpr
    (star.same_iff.mpr fun _ ↦ rfl)

/-- ... and every global minimum-variance point of the star is that point. -/
theorem isGlobalMV_iff (q : Point star) : star.IsGlobalMV q ↔ star.Same q balancePoint :=
  (star.isLocalMV_iff_and_isGlobalMV_iff_of_ultrametric (fun i j ↦ by
    rw [leafDist_balancePoint, leafDist_balancePoint]) q).2

/-- The point at distance $1/2$ from the centre on the longest edge is a local minimum-variance
point. -/
theorem isLocalMV_balancePoint : star.IsLocalMV balancePoint :=
  (star.isLocalMV_iff_isBalanced balancePoint).mpr isBalanced_balancePoint

/-- The centre is not a local minimum-variance point. -/
theorem not_isLocalMV_centre : ¬ star.IsLocalMV centre := by
  intro h
  have hs := (star.isLocalMV_iff_and_isGlobalMV_iff_of_ultrametric (fun i j ↦ by
    rw [leafDist_balancePoint, leafDist_balancePoint]) centre).1.mp h
  have h3 := star.same_iff.mp hs 3
  obtain ⟨-, -, h30⟩ := vdist_leaf_centre
  obtain ⟨-, -, g3⟩ := vdist_to_three
  have hl : star.len s(0, 3) = 2 := by change starLen s(0, 3) = 2; simp [starLen]
  have hc : star.dist 3 centre = 2 := by
    rw [MetricTree.dist_def]
    rw [show star.toPoint 3 centre.a centre.b centre.pos = vdist star 3 0 from
      star.toPoint_zero (adj_zero 1 (by decide)) _, h30]
  have hb : star.dist 3 balancePoint = 3 / 2 := by
    rw [MetricTree.dist_def, MetricTree.toPoint_def]
    change min (vdist star 3 0 + 1 / 2) (vdist star 3 3 + (star.len s(0, 3) - 1 / 2)) = 3 / 2
    rw [h30, g3, hl]
    norm_num
  rw [hc, hb] at h3
  norm_num at h3

/-- At the centre the leaf distances are $1, 1, 2$ and the variance is $2/9$. -/
theorem var_centre : star.var centre = 2 / 9 := by
  obtain ⟨h1, h2, h3⟩ := vdist_leaf_centre
  have hd : ∀ i, star.leafDist centre i = vdist star (star.leaf i).1 0 := fun i ↦ by
    rw [MetricTree.leafDist_def, MetricTree.dist_def]
    exact star.toPoint_zero (adj_zero 1 (by decide)) _
  have e0 : star.leafDist centre 0 = 1 := (hd 0).trans h1
  have e1 : star.leafDist centre 1 = 1 := (hd 1).trans h2
  have e2 : star.leafDist centre 2 = 2 := (hd 2).trans h3
  simp only [MetricTree.var_def, MetricTree.mean_def, Fintype.expect_eq_sum_div_card,
    Fin.sum_univ_three, Fintype.card_fin, e0, e1, e2]
  norm_num

/-- On the longest edge only leaf $3$ is on the side of vertex $3$. -/
theorem side_three : Cslib.Bioinformatics.Phylogenetics.NeighborJoining.side starGraph
    (fun i ↦ (starLeaf i).1) 3 0 = {2} := by
  classical
  have hadj : star.G.Adj 0 3 := adj_zero 3 (by decide)
  ext i
  simp only [Cslib.Bioinformatics.Phylogenetics.NeighborJoining.side, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_singleton]
  refine (Cslib.Bioinformatics.Phylogenetics.TreeBridge.reachable_deleteEdges_iff_dist_lt
    star.isTree hadj.symm _).trans ?_
  have hd : ∀ v : Fin 4, v ≠ 0 → star.G.dist v 0 = 1 := fun v hv ↦
    SimpleGraph.dist_eq_one_iff_adj.mpr (adj_zero v hv).symm
  have hpos : ∀ v : Fin 4, v ≠ 3 → 0 < star.G.dist v 3 := fun v hv ↦
    star.isTree.connected.pos_dist_of_ne hv
  fin_cases i
  · change star.G.dist 1 3 < star.G.dist 1 0 ↔ (0 : Fin 3) = 2
    rw [hd 1 (by decide)]
    have := hpos 1 (by decide)
    constructor
    · intro h; omega
    · intro h; exact absurd h (by decide)
  · change star.G.dist 2 3 < star.G.dist 2 0 ↔ (1 : Fin 3) = 2
    rw [hd 2 (by decide)]
    have := hpos 2 (by decide)
    constructor
    · intro h; omega
    · intro h; exact absurd h (by decide)
  · change star.G.dist 3 3 < star.G.dist 3 0 ↔ (2 : Fin 3) = 2
    rw [SimpleGraph.dist_self, hd 3 (by decide)]
    simp

/-- The quadratic variance on the longest edge, at its point at distance $1/2$ from the centre. -/
theorem var_balancePoint_eq_quadratic :
    star.var balancePoint = 8 / 9 * (1 / 2) ^ 2 - 8 / 9 * (1 / 2) + 2 / 9 := by
  have hadj : star.G.Adj 0 3 := adj_zero 3 (by decide)
  obtain ⟨h1, h2, h3⟩ := vdist_leaf_centre
  obtain ⟨-, -, g3⟩ := vdist_to_three
  have hl : starLen s(0, 3) = 2 := by simp [starLen]
  have hq := star.var_eq_quadratic hadj (x := 1 / 2) (by norm_num)
    (by change (1 : ℝ) / 2 ≤ starLen s(0, 3); rw [hl]; norm_num)
  simp only at hq
  have hcard : ((Cslib.Bioinformatics.Phylogenetics.NeighborJoining.side starGraph
      (fun i ↦ (starLeaf i).1) 3 0).card : ℝ) = 1 := by rw [side_three]; simp
  have f0 : vdist star (star.leaf 0).1 0 = 1 := h1
  have f1 : vdist star (star.leaf 1).1 0 = 1 := h2
  have f2 : vdist star (star.leaf 2).1 0 = 2 := h3
  have hsumAll : star.sumAll 0 = 4 := by
    simp only [MetricTree.sumAll_def, Fin.sum_univ_three, f0, f1, f2]
    norm_num
  have hsumIn : star.sumIn 0 3 = 0 := by
    rw [MetricTree.sumIn_def]
    erw [side_three, Finset.sum_singleton]
    exact g3
  have hvarAt : star.varAt 0 = 2 / 9 := by
    simp only [MetricTree.varAt_def, Fintype.expect_eq_sum_div_card, Fin.sum_univ_three,
      Fintype.card_fin, f0, f1, f2]
    norm_num
  have hn : (Fintype.card (Fin 3) : ℝ) = 3 := by simp
  have hb : (⟨0, 3, hadj, 1 / 2, by norm_num, by
      change (1 : ℝ) / 2 ≤ starLen s(0, 3); rw [hl]; norm_num⟩ : Point star) = balancePoint := rfl
  rw [hb] at hq
  rw [hq]
  erw [hcard, hsumAll, hsumIn, hvarAt, hl, hn]
  norm_num

/-- The variance at the balance point is
$0 = \frac{8}{9} \cdot \frac{1}{4} - \frac{8}{9} \cdot \frac{1}{2} + \frac{2}{9}$. -/
theorem var_balancePoint : star.var balancePoint = 0 :=
  star.var_eq_zero_of_ultrametric fun i j ↦ by rw [leafDist_balancePoint, leafDist_balancePoint]

/-- On the longest edge of the star, of length $2$, a local minimum-variance point at distance
$x$ from the centre with $0 < x < 2$ is at $x = 1/2$. -/
theorem pos_eq_of_isLocalMV_star {x : ℝ} (hx0 : 0 < x) (hxl : x < star.len s(0, 3))
    (hlm : star.IsLocalMV ⟨0, 3, adj_zero 3 (by decide), x, hx0.le, hxl.le⟩) : x = 1 / 2 := by
  have hadj : star.G.Adj 0 3 := adj_zero 3 (by decide)
  have hl : starLen s(0, 3) = 2 := by simp [starLen]
  have h := star.pos_eq_of_isLocalMV hadj hx0 hxl hlm
  obtain ⟨h1, h2, h3⟩ := vdist_leaf_centre
  obtain ⟨-, -, g3⟩ := vdist_to_three
  have f0 : vdist star (star.leaf 0).1 0 = 1 := h1
  have f1 : vdist star (star.leaf 1).1 0 = 1 := h2
  have f2 : vdist star (star.leaf 2).1 0 = 2 := h3
  have hcard : ((Cslib.Bioinformatics.Phylogenetics.NeighborJoining.side starGraph
      (fun i ↦ (starLeaf i).1) 3 0).card : ℝ) = 1 := by rw [side_three]; simp
  have hsumAll : star.sumAll 0 = 4 := by
    simp only [MetricTree.sumAll_def, Fin.sum_univ_three, f0, f1, f2]
    norm_num
  have hsumIn : star.sumIn 0 3 = 0 := by
    rw [MetricTree.sumIn_def]
    erw [side_three, Finset.sum_singleton]
    exact g3
  have hn : (Fintype.card (Fin 3) : ℝ) = 3 := by simp
  have hl' : star.len s(0, 3) = 2 := hl
  erw [hcard, hsumAll, hsumIn, hl', hn] at h
  norm_num at h
  linarith

/-- The star with all three leaf edges of length $1$. -/
noncomputable abbrev unitStar : MetricTree (Fin 3) where
  V := Fin 4
  G := starGraph
  isTree := starGraph_isTree
  len _ := 1
  len_pos _ _ := one_pos
  leaf := starLeaf

/-- The centre of the unit star, as a point. -/
noncomputable def unitCentre : Point unitStar :=
  ⟨0, 1, (starGraph_adj 0 1).mpr ⟨by decide, Or.inl rfl⟩, 0, le_rfl, zero_le_one⟩

/-- Every leaf of the unit star is at distance $1$ from the centre. -/
theorem leafDist_unitCentre (i : Fin 3) : unitStar.leafDist unitCentre i = 1 := by
  have hadj : unitStar.G.Adj 0 1 := (starGraph_adj 0 1).mpr ⟨by decide, Or.inl rfl⟩
  have h : unitStar.leafDist unitCentre i = vdist unitStar (unitStar.leaf i).1 0 := by
    rw [MetricTree.leafDist_def, MetricTree.dist_def]
    exact unitStar.toPoint_zero hadj _
  have hi : (unitStar.leaf i).1 ≠ 0 := fun h0 ↦ by
    have := (unitStar.leaf i).2
    rw [h0] at this
    exact absurd this (by rw [starGraph_degree_zero]; decide)
  rw [h, unitStar.vdist_adj ((starGraph_adj _ 0).mpr ⟨hi, Or.inr rfl⟩)]

/-- The centre of the unit star, a vertex, is a balance point ... -/
theorem isBalanced_unitCentre : unitStar.IsBalanced unitCentre :=
  (unitStar.isBalanced_iff_same_of_ultrametric (fun i j ↦ by
    rw [leafDist_unitCentre, leafDist_unitCentre]) unitCentre).mpr
    (unitStar.same_iff.mpr fun _ ↦ rfl)

/-- ... and every global minimum-variance point of the unit star is its centre. -/
theorem isGlobalMV_unitStar_iff (q : Point unitStar) :
    unitStar.IsGlobalMV q ↔ unitStar.Same q unitCentre :=
  (unitStar.isLocalMV_iff_and_isGlobalMV_iff_of_ultrametric (fun i j ↦ by
    rw [leafDist_unitCentre, leafDist_unitCentre]) q).2

/-- On the star with leaf edges $1$, $1$ and $2$ rooted at the centre, the point that the MinVar
rooting algorithm finds, on any edge with the smallest computed variance, is the balance point. -/
theorem minVarRoot_star (v : Fin 4) (hv : v ≠ 0)
    (hmin : ∀ w, w ≠ 0 → star.edgeMinVar 0 v ≤ star.edgeMinVar 0 w) :
    star.Same ⟨star.parentTo 0 v, v, (star.adj_parentTo hv).symm, star.optimalPosition 0 v,
      star.optimalPosition_nonneg hv, star.optimalPosition_le hv⟩ balancePoint :=
  (isGlobalMV_iff _).mp ((star.minVarRoot_isGlobalMV 0).2 v hv hmin).1

/-- On the star with leaf edges $1$, $1$ and $2$, some memory is a correct output of the MinVar
program for the identity numbering rooted at the centre. -/
theorem exists_minVarOutputs_star :
    ∃ mem, star.MinVarOutputs 0 (Equiv.refl (Fin 4)) mem :=
  star.exists_minVarOutputs 0 _

end DomainsTest.Biology.Phylogenetics.MinimumVarianceRooting

end
