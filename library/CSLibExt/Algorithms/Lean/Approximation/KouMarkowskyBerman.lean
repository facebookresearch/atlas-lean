/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.TerminalSteinerMST
public import MathlibExt.Combinatorics.SimpleGraph.WeightedDistance
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real

/-!
# The Kou–Markowsky–Berman heuristic for Steiner tree in graphs

A connected simple graph `G` on a finite vertex type carries nonnegative edge weights `w`, which
need not satisfy the triangle inequality, and `R` is a set of terminals. The metric completion on
`R` is the complete graph on `R` whose edge `{a, b}` costs the weighted distance `d_G(a, b)`
(`SimpleGraph.weightedDist`). The Kou–Markowsky–Berman heuristic takes a minimum spanning tree of
the metric completion and replaces each of its edges `{a, b}` by the edges of a shortest path from
`a` to `b` in `G`. `IsKouMarkowskyBermanOutput` describes every graph these steps can produce,
whichever minimum spanning tree and shortest paths they choose.

`kouMarkowskyBerman_two_approx` shows that every output connects `R` and weighs at most twice any
Steiner tree for `R` in `G`; in particular it weighs at most twice the optimum Steiner tree
weight. Shortest-path distances satisfy the triangle inequality, so the proof applies the metric
bound `TerminalSteinerMST.Costs.terminalMST_two_approx` to them. Trees are nonempty, so no graph
is an output when `R` is empty. The shortest-path costs `shortestPathCosts` are symmetric and
vanish on the diagonal by `SimpleGraph.weightedDist_comm` and `SimpleGraph.weightedDist_self`.

## References

* [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*
  (Exercise 2.5(b), pp. 59–60)][williamson2011designweb]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Approximation.KouMarkowskyBerman

open scoped BigOperators NNReal ENNReal
open SimpleGraph
open Cslib.Algorithms.Lean.Approximation.TerminalSteinerMST (Costs)
open Cslib.Algorithms.Lean.MinimumSpanningTree (IsMinimumSpanningTree)

variable {V : Type*}

/-- **Shortest-path costs.** For a simple graph $G$ with nonnegative edge weights $w$, the
shortest-path costs are the symmetric cost function, zero on the diagonal, that gives two vertices
$u$ and $v$ the cost $d_G(u, v)$, the weighted distance: the infimum, over the walks from $u$ to
$v$ in $G$, of the sum of $w$ over the edges of the walk counted with multiplicity, taken as $0$
when $v$ is not reachable from $u$.

Source: [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*
(electronic web edition, Exercise 2.5(b), p. 60)][williamson2011designweb]. -/
noncomputable def shortestPathCosts (G : SimpleGraph V) (w : Sym2 V → ℝ≥0) : Costs V where
  weight u v := (G.weightedDist w u v).toNNReal
  symmetric u v := congrArg ENNReal.toNNReal (G.weightedDist_comm w u v)
  weight_self u :=
    (congrArg ENNReal.toNNReal (G.weightedDist_self w u)).trans ENNReal.toNNReal_zero

/-- **Metric completion.** For a simple graph $G$ with nonnegative edge weights $w$ and a finite
set $R$ of terminals, the metric completion on $R$ is the complete graph on $R$ in which each
edge $\{a, b\}$ has the real weight $d_G(a, b)$, the weighted distance in $G$: the infimum of the
weights of the walks from $a$ to $b$ in $G$, taken as $0$ when $b$ is not reachable from $a$.

Source: [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*
(electronic web edition, Exercise 2.5(b), p. 60)][williamson2011designweb]. -/
noncomputable def metricCompletion (G : SimpleGraph V) (w : Sym2 V → ℝ≥0) (R : Finset V) :
    (⊤ : SimpleGraph R).edgeSet → ℝ :=
  (shortestPathCosts G w).completeEdgeWeight R

/-- **Outputs of the Kou–Markowsky–Berman heuristic.** Let $G$ be a simple graph with
nonnegative edge weights $w$, $R$ a finite set of terminals, and $d_G(a, b)$ the weighted
distance in $G$ (the infimum of the weights of the walks from $a$ to $b$, taken as $0$ when $b$
is not reachable from $a$). A simple graph $H$ on the vertices of $G$ is an output of the
Kou–Markowsky–Berman heuristic when there are

* a minimum spanning tree $T$ of the metric completion on $R$: a tree on $R$ whose sum of
  $d_G(a, b)$ over its edges $\{a, b\}$ is at most that of every tree on $R$; and
* for each edge $\{a, b\}$ of $T$, a shortest path $P_{ab}$ from $a$ to $b$ in $G$: a path whose
  weight, the sum of $w$ over its edges, equals $d_G(a, b)$, with $P_{ba}$ the reverse of
  $P_{ab}$ (one path for each edge of $T$);

such that the edges of $H$ are exactly the edges of the paths $P_{ab}$. There is no output when
$R$ is empty.

Source: [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*
(electronic web edition, Exercise 2.5(b), pp. 59–60)][williamson2011designweb]. -/
def IsKouMarkowskyBermanOutput (G : SimpleGraph V) (w : Sym2 V → ℝ≥0) (R : Finset V)
    (H : SimpleGraph V) : Prop :=
  ∃ T : SimpleGraph R, IsMinimumSpanningTree (metricCompletion G w R) T ∧
    ∃ P : ∀ a b : R, T.Adj a b → G.Walk a b,
      (∀ a b h, (P a b h).IsPath ∧ ((P a b h).weight w : ℝ≥0∞) = G.weightedDist w a b) ∧
      (∀ a b h, P b a h.symm = (P a b h).reverse) ∧
      H.edgeSet = {e | ∃ a b h, e ∈ (P a b h).edges}

private theorem weightedDist_ne_top {G : SimpleGraph V} (hG : G.Connected) (w : Sym2 V → ℝ≥0)
    (u v : V) : G.weightedDist w u v ≠ ⊤ :=
  fun h => (weightedDist_eq_top_iff w).mp h (hG.preconnected u v)

private theorem shortestPathCosts_triangle {G : SimpleGraph V} (hG : G.Connected)
    (w : Sym2 V → ℝ≥0) (x y z : V) :
    (shortestPathCosts G w).weight x z ≤
      (shortestPathCosts G w).weight x y + (shortestPathCosts G w).weight y z := by
  have hxy := weightedDist_ne_top hG w x y
  have hyz := weightedDist_ne_top hG w y z
  change (G.weightedDist w x z).toNNReal ≤
    (G.weightedDist w x y).toNNReal + (G.weightedDist w y z).toNNReal
  rw [← ENNReal.toNNReal_add hxy hyz]
  exact ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨hxy, hyz⟩)
    (G.weightedDist_triangle w x y z)

private theorem shortestPathCosts_le_of_adj {G : SimpleGraph V} (w : Sym2 V → ℝ≥0) {x y : V}
    (h : G.Adj x y) : (shortestPathCosts G w).weight x y ≤ w s(x, y) := by
  have hle : G.weightedDist w x y ≤ (w s(x, y) : ℝ≥0∞) := by
    simpa using weightedDist_le_walk w h.toWalk
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.toNNReal_coe _)

-- A walk attaining the weighted distance can be shortened to a path attaining it.
private theorem exists_isPath_weight_eq [Finite V] {G : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) (w : Sym2 V → ℝ≥0) :
    ∃ p : G.Walk u v, p.IsPath ∧ (p.weight w : ℝ≥0∞) = G.weightedDist w u v := by
  classical
  obtain ⟨q, hq⟩ := h.exists_walk_weight_eq_weightedDist w
  refine ⟨q.bypass, q.bypass_isPath, le_antisymm ?_ (weightedDist_le_walk w _)⟩
  rw [← hq, ENNReal.coe_le_coe]
  exact (q.edges_bypass_sublist_edges.map w).sum_le_sum fun _ _ => zero_le

private theorem sum_biUnion_le {ι κ : Type*} [DecidableEq ι] (s : Finset κ) (t : κ → Finset ι)
    (f : ι → ℝ≥0) : ∑ x ∈ s.biUnion t, f x ≤ ∑ k ∈ s, ∑ x ∈ t k, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc ∑ x ∈ t a ∪ s.biUnion t, f x
        ≤ ∑ x ∈ t a ∪ s.biUnion t, f x + ∑ x ∈ t a ∩ s.biUnion t, f x := le_self_add
      _ = ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := Finset.sum_union_inter
      _ ≤ ∑ x ∈ t a, f x + ∑ k ∈ s, ∑ x ∈ t k, f x := add_le_add le_rfl ih

-- State the sum using the caller's edge enumeration rather than the classical one in `graphCost`.
private theorem graphCost_eq_sum (d : Costs V) {S : Finset V} (G : SimpleGraph S)
    [Fintype G.edgeSet] :
    d.graphCost G = ∑ e ∈ G.edgeFinset, d.edgeCost (e.map Subtype.val) := by
  unfold Costs.graphCost
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

open Classical in
/-- **The Kou–Markowsky–Berman heuristic is a 2-approximation for Steiner tree in graphs.** Let
$G$ be a connected simple graph on a finite vertex type, with nonnegative edge weights $w$ that
need not satisfy the triangle inequality, and let $R$ be a set of terminals. Let $H$ be an output
of the Kou–Markowsky–Berman heuristic: for a minimum spanning tree $T$ of the metric completion on
$R$, whose edge $\{a, b\}$ has weight the weighted distance $d_G(a, b)$, the edges of $H$ are
exactly those of chosen shortest paths in $G$, one between the endpoints of each edge of $T$.
Then any two terminals are joined by a walk in $H$, and the weight $\sum_{e \in E(H)} w(e)$ of
$H$ is at most twice the weight $\sum_{e \in E(U)} w(e)$ of every Steiner tree $U$ for $R$ in
$G$, that is, of every tree $U$ on a set $W$ of vertices with $R \subseteq W$ whose edges are
edges of $G$. There is no output when $R$ is empty.

Source: [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*
(electronic web edition, Exercise 2.5(b), pp. 59–60)][williamson2011designweb]. -/
theorem kouMarkowskyBerman_two_approx [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ≥0} {R : Finset V} {H : SimpleGraph V}
    (hH : IsKouMarkowskyBermanOutput G w R H) :
    (∀ a ∈ R, ∀ b ∈ R, H.Reachable a b) ∧
      ∀ (W : Finset V) (U : SimpleGraph W), R ⊆ W → U.IsTree →
        (∀ x y, U.Adj x y → G.Adj x y) →
          ∑ e ∈ H.edgeFinset, w e ≤ 2 * ∑ e ∈ U.edgeFinset, w (e.map Subtype.val) := by
  obtain ⟨T, hT, P, hP, hrev, hE⟩ := hH
  set d := shortestPathCosts G w
  have hTtree : T.IsTree := (d.isMinimumSpanningTree_iff_graphCost.mp hT).1
  have hPH (a b : R) (h : T.Adj a b) : ∀ e ∈ (P a b h).edges, e ∈ H.edgeSet := by
    intro e he
    rw [hE]
    exact ⟨a, b, h, he⟩
  refine ⟨fun a ha b hb => ?_, fun W U hRW hU hUG => ?_⟩
  · have hab := hTtree.connected.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    rw [reachable_iff_reflTransGen] at hab ⊢
    exact Relation.ReflTransGen.lift' Subtype.val (fun x y h =>
      (reachable_iff_reflTransGen _ _).mp ⟨(P x y h).transfer H (hPH x y h)⟩) _ _ hab
  -- Each edge of `T` contributes the edges of its path, which weigh its cost in `d`.
  let pe : Sym2 R → Finset (Sym2 V) := fun e =>
    Finset.univ.filter fun x => ∃ a b h, s(a, b) = e ∧ x ∈ (P a b h).edges
  have hsub : H.edgeFinset ⊆ T.edgeFinset.biUnion pe := by
    intro x hx
    rw [mem_edgeFinset, hE] at hx
    obtain ⟨a, b, h, hx⟩ := hx
    exact Finset.mem_biUnion.mpr ⟨s(a, b), mem_edgeFinset.mpr h,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, h, rfl, hx⟩⟩
  have hpe : ∀ e ∈ T.edgeFinset, ∑ x ∈ pe e, w x ≤ d.edgeCost (e.map Subtype.val) := by
    intro e he
    induction e using Sym2.ind with
    | mk a b =>
      have h : T.Adj a b := mem_edgeFinset.mp he
      have hpath : pe s(a, b) ⊆ (P a b h).edges.toFinset := by
        intro x hx
        obtain ⟨-, a', b', h', hab, hmem⟩ := Finset.mem_filter.mp hx
        rw [List.mem_toFinset]
        rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hmem
        · rwa [hrev _ _ h, Walk.edges_reverse, List.mem_reverse] at hmem
      calc ∑ x ∈ pe s(a, b), w x ≤ ∑ x ∈ (P a b h).edges.toFinset, w x :=
            Finset.sum_le_sum_of_subset hpath
        _ = (P a b h).weight w := List.sum_toFinset w (hP a b h).1.isTrail.edges_nodup
        _ = d.edgeCost (s(a, b).map Subtype.val) := by
          rw [Sym2.map_mk, Costs.edgeCost_mk]
          change _ = (G.weightedDist w a b).toNNReal
          rw [← (hP a b h).2, ENNReal.toNNReal_coe]
  have hRne : R.Nonempty := by
    obtain ⟨x⟩ := hTtree.connected.nonempty
    exact ⟨x.1, x.2⟩
  calc ∑ e ∈ H.edgeFinset, w e ≤ ∑ x ∈ T.edgeFinset.biUnion pe, w x :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ e ∈ T.edgeFinset, ∑ x ∈ pe e, w x := sum_biUnion_le _ _ _
    _ ≤ ∑ e ∈ T.edgeFinset, d.edgeCost (e.map Subtype.val) := Finset.sum_le_sum hpe
    _ = d.graphCost T := (graphCost_eq_sum d T).symm
    _ ≤ 2 * d.graphCost U :=
      (d.terminalMST_two_approx R hRne (shortestPathCosts_triangle hG w)).2.2 T hT W U hRW hU
    _ = 2 * ∑ e ∈ U.edgeFinset, d.edgeCost (e.map Subtype.val) := by rw [graphCost_eq_sum d U]
    _ ≤ 2 * ∑ e ∈ U.edgeFinset, w (e.map Subtype.val) := by
      gcongr with e he
      induction e using Sym2.ind with
      | mk x y =>
        rw [Sym2.map_mk, Costs.edgeCost_mk]
        exact shortestPathCosts_le_of_adj w (hUG x y (mem_edgeFinset.mp he))

/-- **The Kou–Markowsky–Berman heuristic has an output.** Let $G$ be a connected simple graph on
a finite vertex type, with nonnegative edge weights $w$, and let $R$ be a nonempty set of
terminals. Then some simple graph on the vertices of $G$ is an output of the
Kou–Markowsky–Berman heuristic: its edges are exactly those of chosen shortest paths in $G$, one
between the endpoints of each edge of a minimum spanning tree of the metric completion on $R$.

Source: [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*
(electronic web edition, Exercise 2.5(b), pp. 59–60)][williamson2011designweb]. -/
theorem exists_isKouMarkowskyBermanOutput [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (w : Sym2 V → ℝ≥0) {R : Finset V} (hR : R.Nonempty) :
    ∃ H : SimpleGraph V, IsKouMarkowskyBermanOutput G w R H := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨T, hT⟩ :=
    ((shortestPathCosts G w).terminalMST_two_approx R hR (shortestPathCosts_triangle hG w)).1
  choose Q hQ using fun u v : V => exists_isPath_weight_eq (hG.preconnected u v) w
  -- Orient each edge of `T` by an auxiliary linear order, so its two directions share one path.
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let P : ∀ a b : R, T.Adj a b → G.Walk a b := fun a b _ =>
    if (a : V) < b then Q a b else (Q b a).reverse
  refine ⟨fromEdgeSet {e | ∃ a b h, e ∈ (P a b h).edges}, T, hT, P, fun a b h => ?_,
    fun a b h => ?_, ?_⟩
  · by_cases hab : (a : V) < b
    · simpa only [P, ite_eq_left hab] using hQ a b
    · simp only [P, ite_eq_right hab]
      refine ⟨(hQ b a).1.reverse, ?_⟩
      rw [Walk.weight_reverse, (hQ b a).2, weightedDist_comm]
  · have hne : (a : V) ≠ b := fun e => T.ne_of_adj h (Subtype.ext e)
    rcases lt_or_gt_of_ne hne with hab | hba
    · simp only [P, ite_eq_left hab, ite_eq_right (lt_asymm hab)]
    · simp only [P, ite_eq_right (lt_asymm hba), ite_eq_left hba, Walk.reverse_reverse]
  · ext e
    rw [edgeSet_fromEdgeSet, Set.mem_sdiff, and_iff_left_iff_imp]
    rintro ⟨a, b, h, he⟩
    exact G.not_isDiag_of_mem_edgeSet ((P a b h).edges_subset_edgeSet he)

end Cslib.Algorithms.Lean.Approximation.KouMarkowskyBerman
