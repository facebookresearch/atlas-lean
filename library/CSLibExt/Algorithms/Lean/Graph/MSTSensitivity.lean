/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.BottleneckPathKruskal

/-!
# Single-edge sensitivity of a minimum spanning forest

Forcing an unselected non-loop costs the difference between its weight and the largest
weight on its fundamental path. Forbidding a selected edge costs the difference between
the lightest replacement and the removed edge. If the cut has no replacement then the
constraint is infeasible. Parallel input records remain distinct and ties are allowed.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Kruskal

variable {n : ℕ} {g : Graph n} {T U : List (WeightedEdge n)} {e f : WeightedEdge n}

/-- **Edges on the fundamental forest path.** Retain exactly those selected records whose
removal separates the two queried vertices. For connected, distinct endpoints of a forest
this selects the edges of their unique tree path, without choosing its orientation. For vertices
in different components there is no path, so the result is empty.

Source: Pettie, [§1.1, pp. 2–3](https://arxiv.org/pdf/1407.1910v1#page=2), for the path set. -/
def fundamentalPathEdges (T : List (WeightedEdge n)) (u v : Fin n) :
    Finset (WeightedEdge n) :=
  if Connected T u v then T.toFinset.filter (fun f => ¬Connected (T.erase f) u v) else ∅

/-- **Replacement edges across a fundamental cut.** Among valid input records outside the
forest, take those whose endpoints become disconnected when the selected edge is erased.
A parallel edge with a different ordinal is a legitimate replacement.

Source: Pettie, [§1.1, pp. 2–3](https://arxiv.org/pdf/1407.1910v1#page=2), for the fundamental
cut set; Bader and Burkhardt, [§1, p. 1](https://arxiv.org/pdf/1908.03473v4#page=1), for replacement edges. -/
def cutReplacements (g : Graph n) (T : List (WeightedEdge n)) (f : WeightedEdge n) :
    Finset (WeightedEdge n) :=
  (validEdges g).toFinset.filter (fun e => e ∉ T ∧ ¬Connected (T.erase f) e.source e.target)

private theorem path_mem (hc : Connected T e.source e.target) :
    f ∈ fundamentalPathEdges T e.source e.target ↔
    f ∈ T ∧ ¬Connected (T.erase f) e.source e.target := by classical simp [fundamentalPathEdges, hc]

private theorem replacement_mem : e ∈ cutReplacements g T f ↔
    e ∈ validEdges g ∧ e ∉ T ∧ ¬Connected (T.erase f) e.source e.target := by
  classical simp [cutReplacements]

private theorem weight_erase (hf : f ∈ T) : totalWeight T = f.weight + totalWeight (T.erase f) :=
  ((List.perm_cons_erase hf).map WeightedEdge.weight).sum_eq

/-- **Forcing a non-tree edge: the exact constrained optimum.** Delete any heaviest edge
on the fundamental path and insert the required input edge. The result attains the least
total weight among all spanning forests containing that record, with ties permitted.
The weight formula subtracts a selected edge before adding the forced one.

Source: Pettie, [§1.1, pp. 2–3](https://arxiv.org/pdf/1407.1910v1#page=2), gives the maximum
path threshold for distinct weights. The constrained minimum and ties are proved here. -/
theorem forced_edge_optimum (ht : IsSpanningForest g T)
    (best : ∀ U, IsSpanningForest g U → totalWeight T ≤ totalWeight U)
    (valid : e ∈ validEdges g) (outside : e ∉ T)
    (hf : f ∈ fundamentalPathEdges T e.source e.target)
    (heavy : ∀ a ∈ fundamentalPathEdges T e.source e.target, a.weight ≤ f.weight) :
    IsSpanningForest g (e :: T.erase f) ∧
      totalWeight (e :: T.erase f) = totalWeight T - f.weight + e.weight ∧
      IsLeast {w | ∃ U, IsSpanningForest g U ∧ e ∈ U ∧ totalWeight U = w}
        (totalWeight T - f.weight + e.weight) := by
  obtain ⟨mem, sep⟩ := (path_mem (ht.2.2 e valid)).mp hf
  have good := (ht.exchange_iff mem valid).mpr sep
  have weight := weight_erase mem
  have val : totalWeight (e :: T.erase f) = totalWeight T - f.weight + e.weight := by
    change e.weight + totalWeight (T.erase f) = _; omega
  refine ⟨good, val, ⟨_, good, List.mem_cons_self, val⟩, ?_⟩
  rintro w ⟨U, hu, he, rfl⟩
  obtain ⟨a, hat, _, path, cut⟩ := hu.exists_symmetric_exchange ht he outside
  have ha := heavy a ((path_mem (ht.2.2 e valid)).mpr ⟨hat, path⟩)
  have lower := best _ ((hu.exchange_iff he (ht.1 a hat)).mpr cut)
  change totalWeight T ≤ a.weight + totalWeight (U.erase e) at lower
  have := weight_erase he; omega

/-- **Forbidding a tree edge: the exact constrained optimum.** Insert any lightest valid
non-tree edge crossing the cut left by deletion. This single swap minimizes the total
weight over all spanning forests avoiding the forbidden record.

Source: Bader and Burkhardt, [§1, p. 1](https://arxiv.org/pdf/1908.03473v4#page=1), for the
lightest reconnecting edge; Pettie, [§1.1, pp. 2–3](https://arxiv.org/pdf/1407.1910v1#page=2),
for the fundamental cut threshold. The tied-weight least-element form is proved here. -/
theorem forbidden_edge_optimum (ht : IsSpanningForest g T)
    (best : ∀ U, IsSpanningForest g U → totalWeight T ≤ totalWeight U) (hf : f ∈ T)
    (he : e ∈ cutReplacements g T f)
    (light : ∀ a ∈ cutReplacements g T f, e.weight ≤ a.weight) :
    IsSpanningForest g (e :: T.erase f) ∧ f ∉ e :: T.erase f ∧
      totalWeight (e :: T.erase f) = totalWeight T - f.weight + e.weight ∧
      IsLeast {w | ∃ U, IsSpanningForest g U ∧ f ∉ U ∧ totalWeight U = w}
        (totalWeight T - f.weight + e.weight) := by
  obtain ⟨valid, outside, sep⟩ := replacement_mem.mp he
  have good := (ht.exchange_iff hf valid).mpr sep
  have ne : f ≠ e := fun eq => outside (eq ▸ hf)
  have absent : f ∉ e :: T.erase f := by simp [ne, (ht.2.1.separates_erase hf).1]
  have weight := weight_erase hf
  have val : totalWeight (e :: T.erase f) = totalWeight T - f.weight + e.weight := by
    change e.weight + totalWeight (T.erase f) = _; omega
  refine ⟨good, absent, val, ⟨_, good, absent, val⟩, ?_⟩
  rintro w ⟨U, hu, miss, rfl⟩
  obtain ⟨a, hau, hat, path, cut⟩ := ht.exists_symmetric_exchange hu hf miss
  have ha := light a (replacement_mem.mpr ⟨hu.1 a hau, hat, cut⟩)
  have lower := best _ ((hu.exchange_iff hau (ht.1 f hf)).mpr path)
  change totalWeight T ≤ f.weight + totalWeight (U.erase a) at lower
  have := weight_erase hau; omega

/-- **A bridge has no feasible exclusion.** For a selected edge, a spanning forest that
avoids it exists if and only if the fundamental cut has a replacement. In particular an
empty cut set denotes infeasibility rather than a zero or finite penalty.

Source: Pettie, [§1.1, p. 3](https://arxiv.org/pdf/1407.1910v1#page=3), for the empty-cut
case of tree-edge sensitivity. -/
theorem exists_forest_avoiding_iff (ht : IsSpanningForest g T) (hf : f ∈ T) :
    (∃ U, IsSpanningForest g U ∧ f ∉ U) ↔ (cutReplacements g T f).Nonempty := by
  constructor
  · rintro ⟨U, hu, miss⟩
    obtain ⟨a, hau, hat, _, cut⟩ := ht.exists_symmetric_exchange hu hf miss
    exact ⟨a, replacement_mem.mpr ⟨hu.1 a hau, hat, cut⟩⟩
  · rintro ⟨e, he⟩
    obtain ⟨valid, outside, sep⟩ := replacement_mem.mp he
    have ne : f ≠ e := fun eq => outside (eq ▸ hf)
    exact ⟨_, (ht.exchange_iff hf valid).mpr sep, by simp [ne, (ht.2.1.separates_erase hf).1]⟩

/-- **Every valid non-loop outside Kruskal's forest has a forcing optimum.** Some heaviest
path edge can be removed. This gives an attained constrained minimum, even when weights
are tied or the input graph is disconnected.

Source: Pettie, [§1.1, pp. 2–3](https://arxiv.org/pdf/1407.1910v1#page=2), for the non-tree
edge threshold; the existence statement uses `kruskal_isSpanningForest` and `kruskal_minimal`. -/
theorem kruskal_forced_minimum (valid : e ∈ validEdges g) (outside : e ∉ kruskal g)
    (nonloop : e.source ≠ e.target) :
    ∃ f ∈ fundamentalPathEdges (kruskal g) e.source e.target,
      (∀ a ∈ fundamentalPathEdges (kruskal g) e.source e.target, a.weight ≤ f.weight) ∧
      IsSpanningForest g (e :: (kruskal g).erase f) ∧
      IsLeast {w | ∃ U, IsSpanningForest g U ∧ e ∈ U ∧ totalWeight U = w}
        (totalWeight (kruskal g) - f.weight + e.weight) := by
  classical
  have ht := kruskal_isSpanningForest g
  obtain ⟨z, hz, sep⟩ := ht.2.1.exists_separating_edge (ht.2.2 e valid) nonloop
  obtain ⟨f, hf, hm⟩ := Finset.exists_max_image _ WeightedEdge.weight
    ⟨z, (path_mem (ht.2.2 e valid)).mpr ⟨hz, sep⟩⟩
  obtain ⟨hs, _, ho⟩ := forced_edge_optimum ht (kruskal_minimal g) valid outside hf hm
  exact ⟨f, hf, hm, hs, ho⟩

/-- **Exactly the valid non-loops can be forced into a spanning forest.** A record outside
the validated input is inadmissible, and a self-loop cannot be part of an acyclic list.
Every other input edge is in the chosen forest or admits a fundamental-path exchange.

Source: Pettie, [§1.1, p. 2](https://arxiv.org/pdf/1407.1910v1#page=2), for the fundamental
cycle exchange. The validation and self-loop boundary cases are handled here. -/
theorem exists_forest_containing_iff : (∃ U, IsSpanningForest g U ∧ e ∈ U) ↔
    e ∈ validEdges g ∧ e.source ≠ e.target := by
  constructor
  · rintro ⟨U, hu, he⟩
    refine ⟨hu.1 e he, fun eq => (hu.2.1.separates_erase he).2 ?_⟩
    rw [eq]; exact (connected_iff_reachable_edgeListGraph _ _ _).mpr .rfl
  · rintro ⟨valid, nonloop⟩
    by_cases hin : e ∈ kruskal g
    · exact ⟨_, kruskal_isSpanningForest g, hin⟩
    · obtain ⟨f, _, _, good, _⟩ := kruskal_forced_minimum valid hin nonloop
      exact ⟨_, good, List.mem_cons_self⟩

/-- **Exclusion in Kruskal's forest attains the lightest replacement cost.** If any
competitor avoids the selected edge, there is a least-weight crossing input edge, and its
single swap attains the minimum over all such competitors. If there is no crossing edge,
there are no competitors at all.

Source: Bader and Burkhardt, [§1, p. 1](https://arxiv.org/pdf/1908.03473v4#page=1), for the
replacement problem; Pettie, [§1.1, p. 3](https://arxiv.org/pdf/1407.1910v1#page=3), for the
minimum cut-edge weight. -/
theorem kruskal_forbidden_minimum (hf : f ∈ kruskal g)
    (feas : ∃ U, IsSpanningForest g U ∧ f ∉ U) :
    ∃ e ∈ cutReplacements g (kruskal g) f,
      (∀ a ∈ cutReplacements g (kruskal g) f, e.weight ≤ a.weight) ∧
      IsSpanningForest g (e :: (kruskal g).erase f) ∧
      IsLeast {w | ∃ U, IsSpanningForest g U ∧ f ∉ U ∧ totalWeight U = w}
        (totalWeight (kruskal g) - f.weight + e.weight) := by
  have ht := kruskal_isSpanningForest g
  obtain ⟨e, he, hm⟩ := Finset.exists_min_image _ WeightedEdge.weight
    ((exists_forest_avoiding_iff ht hf).mp feas)
  obtain ⟨hs, _, _, ho⟩ := forbidden_edge_optimum ht (kruskal_minimal g) hf he hm
  exact ⟨e, he, hm, hs, ho⟩

private theorem erased_le (T : List (WeightedEdge n)) (f : WeightedEdge n) :
    edgeListGraph (T.erase f) ≤ edgeListGraph T := by
  rintro a b ⟨hne, z, hz, hz'⟩; exact ⟨hne, z, List.erase_subset hz, hz'⟩

/-- **The separation test identifies edges on the actual Kruskal path.** A selected record
separates `u` and `v` on deletion exactly when its unordered pair occurs in the simple
path between them. This connects record-sensitive exchange costs to Mathlib walk edges.

Source: Pettie, [§1.1, p. 2](https://arxiv.org/pdf/1407.1910v1#page=2), for the fundamental
path and its inverse cut relation. -/
theorem kruskal_mem_path_iff {u v : Fin n} {p : (edgeListGraph (kruskal g)).Walk u v}
    (hp : p.IsPath) (hf : f ∈ kruskal g) :
    f ∈ fundamentalPathEdges (kruskal g) u v ↔ s(f.source, f.target) ∈ p.edges := by
  classical
  let T := kruskal g
  have mem : f ∈ fundamentalPathEdges T u v ↔ f ∈ T ∧ ¬Connected (T.erase f) u v := by
    have hc : Connected T u v := (connected_iff_reachable_edgeListGraph _ _ _).mpr ⟨p⟩
    simp [fundamentalPathEdges, hc]
  rw [mem]
  constructor
  · rintro ⟨_, sep⟩; by_contra miss
    apply sep; apply (connected_iff_reachable_edgeListGraph _ _ _).mpr
    refine ⟨p.transfer _ ?_⟩
    rintro ⟨a,b⟩ hab
    obtain ⟨hne, z, hz, ends⟩ := p.edges_subset_edgeSet hab
    have ne : z ≠ f := by
      rintro rfl
      exact miss ((Sym2.eq_iff.mpr ends) ▸ hab)
    exact ⟨hne, z, (List.mem_erase_of_ne ne).mpr hz, ends⟩
  · intro onpath
    refine ⟨hf, ?_⟩; intro still
    obtain ⟨q, hq⟩ := ((connected_iff_reachable_edgeListGraph _ _ _).mp still).exists_isPath
    have le := erased_le T f
    have eq : q.mapLe le = p := congrArg Subtype.val
      ((kruskal_edgeListGraph_isAcyclic g).subsingleton_path u v |>.elim ⟨_, hq.mapLe le⟩ ⟨p, hp⟩)
    rw [← eq, q.edges_mapLe_eq_edges le] at onpath
    have adj := (edgeListGraph (T.erase f)).mem_edgeSet.mp (q.edges_subset_edgeSet onpath)
    exact ((kruskal_acyclic g).separates_erase hf).2
      ((connected_iff_reachable_edgeListGraph _ _ _).mpr adj.reachable)

open Cslib.Algorithms.Lean.MinimumSpanningTree in
/-- **A ranked bottleneck path supplies the forced-edge weight certificate.** For a valid
non-loop outside the forest, the vertex list returned by ranked Kruskal is the support
of a simple tree path. A heaviest selected record on that path supplies the exact forced
total-weight optimum. Path bottlenecks use the supplied compatible real weights, whereas
total forest costs use the input's natural weights.

Source: Pettie, [§1.1, pp. 2–3](https://arxiv.org/pdf/1407.1910v1#page=2), for the path
maximum; the link to the ranked path and constrained total weight is proved here. -/
theorem rankedPath_forced_optimum (valid : e ∈ validEdges g) (outside : e ∉ kruskal g)
    (nonloop : e.source ≠ e.target) (w : (edgeListGraph (validEdges g)).edgeSet → ℝ)
    (refines : ∀ a ∈ validEdges g, a.source ≠ a.target → ∀ b ∈ validEdges g, b.source ≠ b.target →
      edgeWeight w s(a.source, a.target) < edgeWeight w s(b.source, b.target) → a.weight < b.weight)
    {path : List (Fin n)} (returned : (rankedKruskalPath g e.source e.target).ret = some path) :
    ∃ p : (edgeListGraph (kruskal g)).Walk e.source e.target, p.IsPath ∧ p.support = path ∧
      (∀ q : (edgeListGraph (validEdges g)).Walk e.source e.target,
        walkBottleneck w p ≤ walkBottleneck w q) ∧
      ∃ f ∈ kruskal g, s(f.source, f.target) ∈ p.edges ∧
        (∀ a ∈ kruskal g, s(a.source, a.target) ∈ p.edges → a.weight ≤ f.weight) ∧
        IsLeast {cost | ∃ U, IsSpanningForest g U ∧ e ∈ U ∧ totalWeight U = cost}
          (totalWeight (kruskal g) - f.weight + e.weight) := by
  obtain ⟨p, hp, hs, hb⟩ := rankedKruskalPath_spec g w refines _ _ returned
  obtain ⟨f, hf, hm, _, opt⟩ := kruskal_forced_minimum valid outside nonloop
  have mem := ((path_mem ((kruskal_isSpanningForest g).2.2 e valid)).mp hf).1
  exact ⟨p, hp, hs, hb, f, mem, (kruskal_mem_path_iff hp mem).mp hf,
    fun a ha he => hm a ((kruskal_mem_path_iff hp ha).mpr he), opt⟩

end Cslib.Algorithms.Lean.Kruskal
