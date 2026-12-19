/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.GomoryHuCuts
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.NNReal.Basic

/-!
# Certifying a cut-equivalent tree by its fundamental cuts

A lightest edge can tie with other edges on the query path. The local Gomory–Hu certificate
makes **every** such edge report both the correct value and a minimizing shore. The graph
capacity array on unordered pairs aggregates parallel edges; a missing edge has weight zero.
-/

public section

namespace Cslib.Algorithms.Lean.Graph

open SimpleGraph Finset
open scoped NNReal
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (cutCapacity IsSTCut isSTCut_iff)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Fundamental shore of a tree edge.** Removing an edge from a tree splits its vertices into
two components. More generally, for any graph and any unordered vertex pair, the shore at $s$
consists of all vertices still reachable from $s$ after deletion of that pair.

Source: J. Li and D. Panigrahi, *Approximate Gomory–Hu Tree Is Faster Than $n-1$ Max-Flows*,
[Definition 1.1, p. 3](https://arxiv.org/pdf/2111.02022v1#page=3). -/
@[expose] noncomputable def fundamentalShore (T : SimpleGraph V) (e : Sym2 V) (s : V) :
    Finset V := by
  classical exact univ.filter ((T.deleteEdges {e}).Reachable s)

omit [DecidableEq V] in
private theorem shore_mem {T : SimpleGraph V} {s x : V} {e : Sym2 V} :
    x ∈ fundamentalShore T e s ↔ (T.deleteEdges {e}).Reachable s x := by
  classical simp [fundamentalShore]

private abbrev cap (w : Sym2 V → ℝ≥0) (S : Finset V) := cutCapacity (fun x y ↦ (w s(x, y) : ℝ)) S

private abbrev light {T : SimpleGraph V} {s t : V} (p : T.Path s t) (c : Sym2 V → ℝ) (e : Sym2 V) :=
  e ∈ p.val.edges ∧ ∀ g ∈ p.val.edges, c e ≤ c g

/-- **Flow-equivalent tree.** A positively weighted tree on the vertices of a finite undirected
capacitated graph is flow-equivalent if every pair of distinct vertices has minimum cut value
equal to the least weight on its tree path. An unordered pair with zero capacity may be absent.

Source: A. Abboud, R. Krauthgamer and O. Trabelsi, *Cut-Equivalent Trees are Optimal for
Min-Cut Queries*, [§1, p. 2](https://arxiv.org/pdf/2009.06090v1#page=2). The definition here
allows arbitrary nonnegative real graph capacities. -/
@[expose] def IsFlowEquivalentTree (w : Sym2 V → ℝ≥0) (T : SimpleGraph V) (c : Sym2 V → ℝ) : Prop :=
  T.IsTree ∧ (∀ e ∈ T.edgeSet, 0 < c e) ∧ ∀ s t (hst : s ≠ t) (p : T.Path s t) e,
    e ∈ p.val.edges → (∀ g ∈ p.val.edges, c e ≤ c g) →
    minSTCutValue (cutCapacity fun x y ↦ (w s(x, y) : ℝ)) s t hst = c e

/-- **Cut-equivalent tree.** A flow-equivalent tree also represents the cuts if, for every
query $s\ne t$ and every lightest edge $e$ on the tree path, deleting $e$ gives a shore
containing $s$ whose capacity in the graph is the weight of $e$ and which minimizes the
$s$–$t$ cut capacity. This includes every tie for the least weight.

Source: A. Abboud, R. Krauthgamer and O. Trabelsi, *Cut-Equivalent Trees are Optimal for
Min-Cut Queries*, [§1, p. 2](https://arxiv.org/pdf/2009.06090v1#page=2). -/
@[expose] def IsCutEquivalentTree (w : Sym2 V → ℝ≥0) (T : SimpleGraph V) (c : Sym2 V → ℝ) : Prop :=
  IsFlowEquivalentTree w T c ∧ ∀ s t : V, s ≠ t → ∀ (p : T.Path s t) e,
    e ∈ p.val.edges → (∀ g ∈ p.val.edges, c e ≤ c g) →
    IsMinimumSTCut (cutCapacity fun x y ↦ (w s(x, y) : ℝ)) s t (fundamentalShore T e s) ∧
    cutCapacity (fun x y ↦ (w s(x, y) : ℝ)) (fundamentalShore T e s) = c e

/-- **Approximate cut-equivalent tree.** For $\varepsilon>0$, a positively weighted tree on
the graph vertices gives a $(1+\varepsilon)$-approximation if, for each distinct $s, t$ and
every lightest edge of their tree path, the component containing $s$ after deletion is an
$s$–$t$ cut. Its graph capacity equals that edge's weight, and lies between the minimum cut
value and $1+\varepsilon$ times that value.

Source: J. Li and D. Panigrahi, *Approximate Gomory–Hu Tree Is Faster Than $n-1$ Max-Flows*,
[Definition 1.1, p. 3](https://arxiv.org/pdf/2111.02022v1#page=3). -/
@[expose] def IsApproxCutEquivalentTree (w : Sym2 V → ℝ≥0) (T : SimpleGraph V)
    (c : Sym2 V → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ T.IsTree ∧ (∀ e ∈ T.edgeSet, 0 < c e) ∧ ∀ s t (hst : s ≠ t) (p : T.Path s t) e,
    e ∈ p.val.edges → (∀ g ∈ p.val.edges, c e ≤ c g) →
    let S := fundamentalShore T e s
    let f := cutCapacity fun x y ↦ (w s(x, y) : ℝ)
    IsSTCut s t S ∧ f S = c e ∧ minSTCutValue f s t hst ≤ f S ∧
      f S ≤ (1 + ε) * minSTCutValue f s t hst

-- An edge on a simple path has an orientation along that path. After removing the edge,
-- the prefix still reaches its first endpoint and the suffix still reaches the target.
omit [Fintype V] [DecidableEq V] in
private theorem along {T : SimpleGraph V} {s t : V} (p : T.Walk s t) (hp : p.IsPath)
    {e : Sym2 V} (he : e ∈ p.edges) : ∃ a b, T.Adj a b ∧ e = s(a, b) ∧
      (T.deleteEdges {e}).Reachable s a ∧ (T.deleteEdges {e}).Reachable b t := by
  induction p with
  | nil => simp at he
  | @cons x y z h q ih =>
    rcases List.mem_cons.mp he with rfl | hq
    · refine ⟨x, y, h, rfl, .refl _, ?_⟩
      exact reachable_deleteEdges_iff_exists_walk.mpr
        ⟨q, (List.nodup_cons.mp hp.isTrail.edges_nodup).1⟩
    · obtain ⟨a, b, hab, heq, ha, hb⟩ := ih hp.of_cons hq
      have hfresh : s(x, y) ∉ q.edges := (List.nodup_cons.mp hp.isTrail.edges_nodup).1
      have hne : s(x, y) ≠ e := fun eq ↦ hfresh (eq ▸ hq)
      have hstep : (T.deleteEdges {e}).Adj x y := deleteEdges_adj.mpr ⟨h, hne⟩
      exact ⟨a, b, hab, heq, hstep.reachable.trans ha, hb⟩

omit [Fintype V] [DecidableEq V] in
private theorem crosses {T : SimpleGraph V} {s t : V} (p : T.Walk s t) (S : Finset V)
    (hs : s ∈ S) (ht : t ∉ S) : ∃ u v, T.Adj u v ∧ s(u, v) ∈ p.edges ∧ u ∈ S ∧ v ∉ S := by
  induction p with
  | nil => exact (ht hs).elim
  | @cons x y z h q ih =>
    by_cases hy : y ∈ S
    · obtain ⟨u, v, ha, he, hu, hv⟩ := ih hy ht
      exact ⟨u, v, ha, List.mem_cons_of_mem _ he, hu, hv⟩
    · exact ⟨x, y, h, List.mem_cons_self, hs, hy⟩

private theorem path_shore {T : SimpleGraph V} (hT : T.IsTree) {s t : V} (p : T.Path s t)
    {e : Sym2 V} (he : e ∈ p.val.edges) : IsSTCut s t (fundamentalShore T e s) ∧
    ∃ a b, T.Adj a b ∧ e = s(a, b) ∧ fundamentalShore T e s = fundamentalShore T e a := by
  obtain ⟨a, b, hab, rfl, hsa, hbt⟩ := along p.val p.prop he
  have hsep := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab)
  refine ⟨isSTCut_iff.mpr ⟨shore_mem.mpr (.refl _), fun ht ↦
    hsep (hsa.symm.trans ((shore_mem.mp ht).trans hbt.symm))⟩, a, b, hab, rfl, ?_⟩
  ext z; rw [shore_mem, shore_mem]; exact ⟨hsa.symm.trans, hsa.trans⟩

/-- **Adjacent-pair certificates characterize cut-equivalent trees.** A positively weighted tree
on the vertices of a finite undirected capacitated graph answers every minimum-cut query
correctly for every lightest edge on its path if and only if it is a weighted Gomory–Hu tree:
for every tree edge $uv$, the component containing $u$ after deletion is a minimum $u$–$v$ cut
of the graph, with capacity equal to the edge weight.

Sources:
- A. Abboud, R. Krauthgamer and O. Trabelsi, *Cut-Equivalent Trees are Optimal for Min-Cut
  Queries*, [§1, p. 2](https://arxiv.org/pdf/2009.06090v1#page=2), for the all-pairs condition
  including ties.
- C. Chekuri, *Gomory-Hu Trees*, [Definition 2, Theorem 1 and Remark 2, pp. 1–2](https://courses.grainger.illinois.edu/cs598csc/sp2010/Lectures/Lecture6.pdf#page=1),
  for equivalence with the adjacent-pair condition. -/
theorem cutEquivalentTree_iff_fundamental_cuts (w : Sym2 V → ℝ≥0) (T : SimpleGraph V)
    (c : Sym2 V → ℝ) (hT : T.IsTree) (hc : ∀ e ∈ T.edgeSet, 0 < c e) :
    IsCutEquivalentTree w T c ↔ ∀ u v, T.Adj u v →
      IsMinimumSTCut (cutCapacity fun x y ↦ (w s(x, y) : ℝ)) u v (fundamentalShore T s(u, v) u) ∧
      cutCapacity (fun x y ↦ (w s(x, y) : ℝ)) (fundamentalShore T s(u, v) u) = c s(u, v) := by
  classical
  constructor
  · intro h u v huv
    exact h.2 u v huv.ne (Path.singleton huv) s(u, v) (by simp [Path.singleton_coe])
      (by simp [Path.singleton_coe])
  · intro edge
    have query (s t : V) (p : T.Path s t) (e : Sym2 V) (hl : light p c e) :
        IsMinimumSTCut (cap w) s t (fundamentalShore T e s) ∧
        cap w (fundamentalShore T e s) = c e := by
      obtain ⟨hcut, a, b, hab, rfl, eqS⟩ := path_shore hT p hl.1
      have capeq := (edge a b hab).2
      rw [← eqS] at capeq
      refine ⟨isMinimumSTCut_iff.mpr ⟨hcut, ?_⟩, capeq⟩
      intro Y hy
      obtain ⟨u, v, huv, he, hsu, htv⟩ :=
        crosses p.val Y (isSTCut_iff.mp hy).1 (isSTCut_iff.mp hy).2
      obtain ⟨hmin, hw⟩ := edge u v huv
      change cap w (fundamentalShore T s(a, b) s) = c s(a, b) at capeq
      rw [capeq]
      have low := (isMinimumSTCut_iff.mp hmin).2 Y (isSTCut_iff.mpr ⟨hsu, htv⟩)
      exact (hl.2 s(u, v) he).trans (hw.ge.trans low)
    refine ⟨⟨hT, hc, fun s t hst p e he hl ↦ ?_⟩,
      fun s t _ p e he hl ↦ query s t p e ⟨he, hl⟩⟩
    obtain ⟨hmin, hw⟩ := query s t p e ⟨he, hl⟩
    exact (minSTCutValue_eq hst hmin).trans hw

/-- **Local certificates for approximate cut-equivalent trees.** Let $T$ be a positively
weighted tree on the vertices of an undirected capacitated graph and let $\varepsilon>0$.
Its fundamental shores give $(1+\varepsilon)$-approximate cuts for all pairs, with the reported
edge weight equal to the shore capacity, if and only if this weight agreement holds for each
tree edge $uv$ and its weight is at most $(1+\varepsilon)\lambda_G(u, v)$.

Source: J. Li and D. Panigrahi, *Approximate Gomory–Hu Tree Is Faster Than $n-1$ Max-Flows*,
[Definition 1.1, p. 3](https://arxiv.org/pdf/2111.02022v1#page=3), for the all-pairs
requirement; the adjacent-pair criterion is derived here. -/
theorem approxCutEquivalentTree_iff_fundamental_cuts (w : Sym2 V → ℝ≥0) (T : SimpleGraph V)
    (c : Sym2 V → ℝ) (hT : T.IsTree) (hc : ∀ e ∈ T.edgeSet, 0 < c e) (ε : ℝ) (hε : 0 < ε) :
    IsApproxCutEquivalentTree w T c ε ↔ ∀ u v (huv : T.Adj u v),
      let f := cutCapacity fun x y ↦ (w s(x, y) : ℝ)
      f (fundamentalShore T s(u, v) u) = c s(u, v) ∧
      c s(u, v) ≤ (1 + ε) * minSTCutValue f u v huv.ne := by
  constructor
  · intro h u v huv
    obtain ⟨_, eq, _, high⟩ := h.2.2.2 u v huv.ne (Path.singleton huv) s(u, v)
      (by simp [Path.singleton_coe]) (by simp [Path.singleton_coe])
    exact ⟨eq, eq ▸ high⟩
  · intro edge
    refine ⟨hε, hT, hc, ?_⟩
    intro s t hst p e he hlight
    obtain ⟨cut, a, b, hab, rfl, shore⟩ := path_shore hT p he
    have cost : cap w (fundamentalShore T s(a, b) s) = c s(a, b) := by
      rw [shore]; exact (edge a b hab).1
    obtain ⟨Y, hY⟩ := exists_isMinimumSTCut (cap w) hst
    have yval := minSTCutValue_eq hst hY
    obtain ⟨hy, hlow⟩ := isMinimumSTCut_iff.mp hY
    refine ⟨cut, cost, yval.le.trans (hlow _ cut), ?_⟩
    obtain ⟨u, v, huv, hpath, hu, hv⟩ := crosses p.val Y (isSTCut_iff.mp hy).1 (isSTCut_iff.mp hy).2
    obtain ⟨Z, hZ⟩ := exists_isMinimumSTCut (cap w) huv.ne
    have uvle := (minSTCutValue_eq huv.ne hZ).le.trans
      ((isMinimumSTCut_iff.mp hZ).2 Y (isSTCut_iff.mpr ⟨hu, hv⟩))
    change cap w (fundamentalShore T s(a, b) s) ≤ (1 + ε) * minSTCutValue (cap w) s t hst
    rw [cost, yval]
    exact (hlight s(u, v) hpath).trans ((edge u v huv).2.trans
      (mul_le_mul_of_nonneg_left uvle (by linarith)))

end Cslib.Algorithms.Lean.Graph
