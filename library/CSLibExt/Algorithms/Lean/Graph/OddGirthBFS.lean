/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.BreadthFirstSearch
public import MathlibExt.Combinatorics.SimpleGraph.OddGirthLayers

/-!
# Computing odd girth with the verified breadth-first search

Scan the reachable distance labels of each source. An adjacency with equal reported
labels contributes a candidate; absent labels contribute nothing. Minimize only after
combining all rows. No bound on running time is asserted for this list implementation.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.BreadthFirstSearch

variable {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]

/-- **Odd-cycle candidates from one BFS row.** For each enumerated vertex with reported
level `d`, emit `2 * d + 1` for each neighbor reporting `some d`. Unreachable
endpoints cannot create a witness. Duplicate neighbor entries only repeat candidates.

Source: Kennedy and King, [Lemma 12, p. 9](https://arxiv.org/pdf/1103.6222v2#page=9),
for a restricted equal-distance edge criterion. The general BFS scan is proved here. -/
def oddLayerRow (g : DirectedAdjacency V) (r : V) : List ℕ :=
  let labels := (bfs g r).distance
  g.vertices.flatMap fun u => match labels u with
    | none => []
    | some d => (g.adjacency u).filterMap fun v =>
        if labels v = some d then some (2 * d + 1) else none

/-- **All-roots BFS odd-girth solver.** Return the least finite candidate over all rows,
or `none` if no reachable edge lies inside a layer. For symmetric loopless adjacency
lists the result is the shortest odd simple cycle length, not merely an odd walk length.

Source: Kashaev and Schäfer, [p. 6](https://arxiv.org/pdf/2211.01699v2#page=6), for odd girth
and its infinite case. The executable all-roots minimization is proved here. -/
def oddGirthBFS (g : DirectedAdjacency V) : Option ℕ :=
  (g.vertices.flatMap (oddLayerRow g)).min?

variable {g : DirectedAdjacency V} {G : SimpleGraph V}

omit [BEq V] [Hashable V] [LawfulBEq V] in
private theorem walks (faithful : ∀ u v, g.Edge u v ↔ G.Adj u v) (n : ℕ) (u v : V) :
    g.Walk n u v ↔ ∃ p : G.Walk u v, p.length = n := by
  induction n generalizing u with
  | zero =>
    rw [DirectedAdjacency.walk_zero_iff]
    constructor
    · rintro rfl; exact ⟨.nil,rfl⟩
    · rintro ⟨p,hp⟩; cases p with
      | nil => rfl
      | cons h p => simp at hp
  | succ n ih =>
    rw [DirectedAdjacency.walk_succ_iff]
    constructor
    · rintro ⟨x,ux,q⟩; obtain ⟨p,hp⟩ := (ih x).mp q
      exact ⟨.cons ((faithful _ _).mp ux) p, by simp [hp]⟩
    · rintro ⟨p,hp⟩; cases p with
      | nil => simp at hp
      | cons h q => exact ⟨_, (faithful _ _).mpr h, (ih _).mpr ⟨q, by simpa using hp⟩⟩

private theorem labels (faithful : ∀ u v, g.Edge u v ↔ G.Adj u v) (r v : V) (d : ℕ) :
    (bfs g r).distance v = some d ↔ G.Reachable r v ∧ G.dist r v = d := by
  rw [distance_eq_some_iff_shortest]
  constructor
  · rintro ⟨h,least⟩; obtain ⟨p, hp⟩ := (walks faithful _ _ _).mp h
    obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
    exact ⟨p.reachable, le_antisymm ((SimpleGraph.dist_le p).trans_eq hp)
      (least _ ((walks faithful _ _ _).mpr ⟨q,hq⟩))⟩
  · rintro ⟨reach,rfl⟩
    refine ⟨(walks faithful _ _ _).mpr reach.exists_walk_length_eq_dist, ?_⟩
    intro k h; obtain ⟨p,hp⟩ := (walks faithful _ _ _).mp h
    exact (SimpleGraph.dist_le p).trans_eq hp

/-- **Exact meaning of each emitted value.** For any faithful adjacency-list presentation
of a simple graph, one row emits just the values of same-layer edges reached from that
source, with distance measured by Mathlib’s graph metric.

Source: Kennedy and King, [Lemma 12, p. 9](https://arxiv.org/pdf/1103.6222v2#page=9), for the
related restricted criterion. The arbitrary-graph BFS implementation link is proved here. -/
theorem mem_oddLayerRow_iff (faithful : ∀ u v, g.Edge u v ↔ G.Adj u v) (r : V) (n : ℕ) :
    n ∈ oddLayerRow g r ↔ ∃ u v, G.Reachable r u ∧ G.Adj u v ∧ G.dist r u = G.dist r v ∧
      2 * G.dist r u + 1 = n := by
  unfold oddLayerRow; dsimp only
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨u,_,h⟩
    cases eq : (bfs g r).distance u with
    | none => simp [eq] at h
    | some d =>
      rw [eq] at h
      obtain ⟨v,uv,hit⟩ := List.mem_filterMap.mp h
      split at hit
      next other =>
        obtain ⟨ru,du⟩ := (labels faithful r u d).mp eq
        obtain ⟨_,dv⟩ := (labels faithful r v d).mp other
        exact ⟨u,v,ru,(faithful _ _).mp uv,du.trans dv.symm,by simpa [du] using hit⟩
      next => contradiction
  · rintro ⟨u,v,ru,uv,eq,rfl⟩
    refine ⟨u,g.vertices_complete u,?_⟩
    rw [(labels faithful r u _).mpr ⟨ru,rfl⟩]
    apply List.mem_filterMap.mpr
    refine ⟨v,(faithful _ _).mpr uv, ?_⟩
    simp [(labels faithful r v _).mpr ⟨ru.trans uv.reachable,eq.symm⟩]

private theorem candidates (faithful : ∀ u v, g.Edge u v ↔ G.Adj u v) (n : ℕ) :
    n ∈ g.vertices.flatMap (oddLayerRow g) ↔ n ∈ G.oddLayerCandidates := by
  rw [List.mem_flatMap]
  simp only [g.vertices_complete, true_and, mem_oddLayerRow_iff faithful]; rfl

/-- **A numeric BFS answer is exactly an attained odd girth.** Each `some n` certifies
that there is an actual simple odd cycle of length `n` and none shorter, and every such
least length is returned. The verifier allows disconnected graphs and repeated entries.

Source: Kashaev and Schäfer, [§1, p. 3](https://arxiv.org/pdf/2211.01699v2#page=3), for the odd
girth objective. The global optimality of the BFS result is proved here. -/
theorem oddGirthBFS_eq_some_iff (faithful : ∀ u v, g.Edge u v ↔ G.Adj u v) (n : ℕ) :
    oddGirthBFS g = some n ↔ IsLeast G.oddCycleLengths n := by
  rw [← SimpleGraph.isLeast_oddLayer_iff, oddGirthBFS, List.min?_eq_some_iff]
  simp only [candidates faithful]; rfl

/-- **The BFS solver returns no value exactly on bipartite inputs.** This includes empty
and disconnected bipartite graphs: missing distances are never treated as level zero.

Source: Kashaev and Schäfer, [p. 6, remark](https://arxiv.org/pdf/2211.01699v2#page=6), for
the bipartite empty case; correctness of the BFS scan is proved here. -/
theorem oddGirthBFS_eq_none_iff (faithful : ∀ u v, g.Edge u v ↔ G.Adj u v) :
    oddGirthBFS g = none ↔ G.IsBipartite := by
  rw [← SimpleGraph.oddLayerCandidates_eq_empty_iff, oddGirthBFS, List.min?_eq_none_iff,
    Set.eq_empty_iff_forall_notMem, List.eq_nil_iff_forall_not_mem]
  simp only [candidates faithful]

/-- **The executable answer computes extended odd girth.** Interpret `none` as infinity
and `some n` as the finite value `n`. The result agrees with the infimum defined using
simple cycles, independently of adjacency-list order.

Source: Kashaev and Schäfer, [§4.2, p. 6](https://arxiv.org/pdf/2211.01699v2#page=6), for the
infinity convention. The equality for the BFS algorithm is proved here. -/
theorem oddCycleGirth_eq_bfs (faithful : ∀ u v, g.Edge u v ↔ G.Adj u v) :
    G.oddCycleGirth = (oddGirthBFS g).elim ⊤ (fun n => (n : ℕ∞)) := by
  cases h : oddGirthBFS g with
  | none => exact G.oddCycleGirth_eq_top_iff.mpr ((oddGirthBFS_eq_none_iff faithful).mp h)
  | some n =>
    have least := (oddGirthBFS_eq_some_iff faithful n).mp h
    change sInf _ = (n : ℕ∞)
    apply le_antisymm
    · exact sInf_le ⟨n,least.1,rfl⟩
    apply le_sInf; rintro _ ⟨m,hm,rfl⟩; exact ENat.natCast_le_natCast.mpr (least.2 hm)

end Cslib.Algorithms.Lean.BreadthFirstSearch
