/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Expander
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pósa rotations and boosters

The fixed endpoint is the *last* vertex in the walk representation. A rotation reverses
the prefix up to the new mobile endpoint and then rejoins the untouched suffix at the pivot.
For a longest simple path, `neighbor_on_path` places every external neighbor of the endpoint
set next to some member of that set on the original path. `posa_bound` counts these neighbors.
Two rounds of rotations give `booster_bound` for connected non-Hamiltonian expanders.
-/
namespace SimpleGraph.Posa
open Finset
variable {V : Type*} {G : SimpleGraph V} {a r : V}

/-- **Paths reached by rotations fixing the last vertex.** From the original path, take
any finite sequence of prefix reversals: the old first vertex must be adjacent to the
pivot, and the prefix ends at the pivot's old predecessor. The source uses nontrivial rotations.
Here a zero-length prefix is also allowed: it leaves the walk unchanged and adds no endpoint.
For a path family, start with a simple walk.

Source: Michael Krivelevich, [*Long paths and Hamiltonicity in random graphs*, §2.3, pp. 6–7](https://arxiv.org/pdf/1507.00205v1#page=7), Pósa's elementary rotations. -/
public inductive Rotated (P : G.Walk a r) : {x : V} → G.Walk x r → Prop where
  /-- **Initial path.** Zero rotations leave the given walk unchanged.

Source: Krivelevich, [§2.3, p. 7](https://arxiv.org/pdf/1507.00205v1#page=7), the family of rotated paths. -/
  | start : Rotated P P
  /-- **One further rotation.** If the mobile endpoint is adjacent to the pivot, break
  the edge entering the pivot and reverse the preceding segment.

Source: Krivelevich, [§2.3, pp. 6–7](https://arxiv.org/pdf/1507.00205v1#page=7), elementary rotation. -/
  | turn {h z v : V} (u : G.Walk h z) (w : G.Walk v r) (old : G.Adj z v) (jump : G.Adj h v)
      (prior : Rotated P (u.append (w.cons old))) : Rotated P (u.reverse.append (w.cons jump))

/-- **Invariant vertex listing.** A sequence of rotations changes only the order of the
vertices: the support lists are permutations and in particular preserve simplicity.

Source: Krivelevich, [§2.3, pp. 6–7](https://arxiv.org/pdf/1507.00205v1#page=7), spanning the original path's vertices after a rotation. -/
public theorem support_perm {P : G.Walk a r} {x} {Q : G.Walk x r} (h : Rotated P Q) :
    Q.support.Perm P.support := by
  induction h with
  | start => rfl
  | turn u w old jump prior ih =>
    apply List.Perm.trans _ ih
    simp only [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_reverse]
    exact (List.reverse_perm _).append_right _

/-- **Extend a rotated path through an outside neighbor.** If a mobile endpoint has an
edge to a vertex outside the original path, prepending that edge produces a simple path
with exactly one more edge. Maximality is not required for this constructive implication.

Source: Krivelevich, [§2.3, p. 7, following Fig. 2](https://arxiv.org/pdf/1507.00205v1#page=7), the extension step. -/
public theorem extend_rotated {P : G.Walk a r} {x v : V} {Q : G.Walk x r} (rot : Rotated P Q)
    (path : P.IsPath) (e : G.Adj v x) (outside : v ∉ P.support) :
    (Q.cons e).IsPath ∧ (Q.cons e).length = P.length + 1 := by
  have perm := support_perm rot
  have simple : Q.IsPath := (Walk.isPath_def Q).mpr (perm.nodup_iff.mpr path.support_nodup)
  refine ⟨simple.cons (fun m => outside (perm.subset m)), ?_⟩
  simpa only [Walk.length_cons, ← Walk.length_support] using perm.length_eq

/-- **The mobile endpoint set.** A vertex belongs if it is the first vertex of an actual
walk obtained by rotations from `P`; the other endpoint stays fixed throughout.

Source: Krivelevich, [§2.3, Lemma 2.5, p. 7](https://arxiv.org/pdf/1507.00205v1#page=7), the endpoint set. -/
@[expose] public def ends (P : G.Walk a r) : Set V := {x | ∃ Q : G.Walk x r, Rotated P Q}

/-- **Maximum-length simple path.** The comparison is against every simple path in the
graph, not only paths with the same endpoints or support.

Source: Krivelevich, [§2.3, Lemma 2.5, p. 7](https://arxiv.org/pdf/1507.00205v1#page=7), longest path. -/
@[expose] public def Longest (P : G.Walk a r) :=
  P.IsPath ∧ ∀ u v (w : G.Walk u v), w.IsPath → w.length ≤ P.length

private lemma rot_long {P : G.Walk a r} {x} {Q : G.Walk x r} (h : Rotated P Q) (m : Longest P) :
    Longest Q := by
  have perm := support_perm h; have l := perm.length_eq
  simp only [Walk.length_support, Nat.add_right_cancel_iff] at l
  exact ⟨by rw [Walk.isPath_def]; exact perm.nodup_iff.mpr m.1.support_nodup,
    fun u v w path => l ▸ m.2 u v w path⟩

private lemma pivot_split {h v : V} {p : G.Walk h r} (m : v ∈ p.support) (ne : h ≠ v) :
    ∃ z, ∃ u : G.Walk h z, ∃ w : G.Walk v r, ∃ e : G.Adj z v, p = u.append (w.cons e) := by
  obtain ⟨q, w, eq⟩ := Walk.mem_support_iff_exists_append.mp m
  have nn := Walk.not_nil_of_ne ne (p := q)
  have e := q.adj_penultimate nn
  exact ⟨_, q.dropLast, w, e, by rw [← Walk.concat_append, Walk.concat_dropLast, eq]⟩

private lemma used_split {h z v x y : V} (u : G.Walk h z) (w : G.Walk v r) (old : G.Adj z v) :
    s(x, y) ∈ (u.append (w.cons old)).edges ↔
      s(x, y) ∈ u.edges ∨ s(x, y) = s(z, v) ∨ s(x, y) ∈ w.edges := by
  simp [Walk.edges_append]

-- If a vertex is neither mobile nor next to a mobile endpoint in the original path,
-- all its incident path edges stay unchanged. It cannot be a pivot: that would make
-- its old neighbor mobile. Only the pivot and the two mobile endpoints can be touched.
private lemma unchanged {P : G.Walk a r} {h v : V} {Q : G.Walk h r} (rot : Rotated P Q)
    (out : v ∉ ends P) (far : ∀ z ∈ ends P, s(v, z) ∉ P.edges) :
    ∀ y, s(v, y) ∈ Q.edges ↔ s(v, y) ∈ P.edges := by
  induction rot with
  | start => simp
  | @turn h z c u w old jump prior ih =>
    have oh : h ∈ ends P := ⟨_, prior⟩; have oz : z ∈ ends P := ⟨_, .turn u w old jump prior⟩
    have vc : v ≠ c := by
      rintro rfl; apply far z oz; apply (ih z).mp; rw [used_split]
      exact Or.inr (Or.inl Sym2.eq_swap)
    intro y; rw [← ih y, used_split, used_split, Walk.edges_reverse, List.mem_reverse]
    have a : s(v, y) ≠ s(h, c) := by
      intro eq; rcases Sym2.eq_iff.mp eq with ⟨e, _⟩ | ⟨e, _⟩ <;>
        first | exact vc e | exact out (e ▸ oh)
    have b : s(v, y) ≠ s(z, c) := by
      intro eq; rcases Sym2.eq_iff.mp eq with ⟨e, _⟩ | ⟨e, _⟩ <;>
        first | exact vc e | exact out (e ▸ oz)
    simp [a, b]

/-- **External neighbors of the endpoints of a longest path.** Start from a longest
simple path with one end fixed, and let $R$ be the set of mobile endpoints. Every vertex
outside $R$ adjacent to a member of $R$ is consecutive on the original path to a member
of $R$. A neighbor outside the support would immediately give a longer simple path.

Source: Krivelevich, [§2.3, Lemma 2.5, p. 7](https://arxiv.org/pdf/1507.00205v1#page=7), Pósa's rotation lemma. -/
public theorem neighbor_on_path {P : G.Walk a r} (long : Longest P) {x v : V} (mobile : x ∈ ends P)
    (out : v ∉ ends P) (e : G.Adj x v) : ∃ z ∈ ends P, s(v, z) ∈ P.edges := by
  obtain ⟨Q, rot⟩ := mobile; have m := rot_long rot long
  have mem : v ∈ Q.support := by
    by_contra no; have big := m.2 _ _ (Q.cons e.symm) (m.1.cons no); simp at big
  obtain ⟨z, u, w, old, eq⟩ := pivot_split mem e.ne; subst Q
  have fresh : z ∈ ends P := ⟨_, .turn u w old e rot⟩
  by_contra! far; apply far z fresh; apply (unchanged rot out far z).mp
  rw [used_split]; exact Or.inr (Or.inl Sym2.eq_swap)

section Count
variable [Fintype V] (G : SimpleGraph V)

/-- **External neighborhood.** Count neighbors outside the supplied vertex set, not the
union of open neighborhoods with some members of the set still present.

Source: Krivelevich, [§2.3, Lemma 2.5 and Corollary 2.6, p. 7](https://arxiv.org/pdf/1507.00205v1#page=7), external neighborhood convention. -/
public noncomputable abbrev outside (S : Finset V) : Finset V := by
  classical exact (G.externalNeighborSet (S : Set V)).toFinset

/-- **Finite rotation endpoint set.** This includes the original mobile endpoint even
if no nontrivial rotation can be made.

Source: Krivelevich, [§2.3, Lemma 2.5, p. 7](https://arxiv.org/pdf/1507.00205v1#page=7). -/
public noncomputable def endpoints (P : G.Walk a r) : Finset V := by
  classical exact (ends P).toFinset

/-- **Endpoint membership gives a rotation witness.** The finite endpoint set contains
exactly the mobile endpoints of walks reachable by rotations with the prescribed fixed end.

Source: Krivelevich, [§2.3, Lemma 2.5, p. 7](https://arxiv.org/pdf/1507.00205v1#page=7). -/
public theorem mem_endpoints {P : G.Walk a r} {x} : x ∈ endpoints G P ↔ x ∈ ends P := by
  classical simp [endpoints]
omit [Fintype V] in
private lemma degree_bound {P : G.Walk a r} (path : P.IsPath) (x : V) (m : x ∈ P.support) :
    (P.toSubgraph.neighborSet x).ncard ≤ 2 := by
  by_cases emp : P.Nil; · cases emp; simp [Walk.toSubgraph, Subgraph.neighborSet]
  obtain ⟨i, eq, hi⟩ := Walk.mem_support_iff_exists_getVert.mp m; subst x
  by_cases first : i = 0; · subst i; simp [path.neighborSet_toSubgraph_startpoint emp]
  by_cases last : i = P.length; · subst i; simp [path.neighborSet_toSubgraph_endpoint emp]
  exact (path.ncard_neighborSet_toSubgraph_internal_eq_two first (by omega)).le

/-- **Pósa's strict endpoint bound.** If `R` is obtained by rotations of one longest
path with fixed last vertex, its external neighborhood has size at most `2|R|−1`. Written
as a strict inequality, this also handles a zero-edge longest path.

Source: Krivelevich, [§2.3, proof of Corollary 2.6, p. 7](https://arxiv.org/pdf/1507.00205v1#page=7), counting predecessors and successors on the original path. -/
public theorem posa_bound {P : G.Walk a r} (long : Longest P) :
    (outside G (endpoints G P)).card < 2 * (endpoints G P).card := by
  classical
  let R := endpoints G P; let N (x : V) := (P.toSubgraph.neighborSet x).toFinset
  have sub : outside G R ⊆ R.biUnion N := by
    intro y m
    obtain ⟨out, x, xm, e⟩ := (G.mem_externalNeighborSet (R : Set V) y).mp (Set.mem_toFinset.mp m)
    obtain ⟨z, zm, used⟩ := neighbor_on_path long ((mem_endpoints G).mp xm)
      (fun h => out ((mem_endpoints G).mpr h)) e
    exact mem_biUnion.mpr ⟨z, (mem_endpoints G).mpr zm,
      Set.mem_toFinset.mpr (Walk.adj_toSubgraph_iff_mem_edges.mpr used).symm⟩
  have total := (card_le_card sub).trans card_biUnion_le
  have first : a ∈ R := (mem_endpoints G).mpr ⟨_, .start⟩
  have small : (N a).card < 2 := by
    by_cases emp : P.Nil
    · cases emp; change (Walk.nil.toSubgraph.neighborSet a).toFinset.card < 2
      rw [← Set.ncard_eq_toFinset_card']; simp [Walk.toSubgraph, Subgraph.neighborSet]
    · simp [N, long.1.neighborSet_toSubgraph_startpoint emp]
  have bound (x) (xm : x ∈ R) : (N x).card ≤ 2 := by
    obtain ⟨Q, rot⟩ := (mem_endpoints G).mp xm
    have mem := (support_perm rot).subset Q.start_mem_support
    simpa only [N, ← Set.ncard_eq_toFinset_card'] using degree_bound G long.1 x mem
  have strict := sum_lt_sum (g := fun _ => 2) bound ⟨a, first, small⟩
  exact total.trans_lt (by simpa [Nat.mul_comm] using strict)

/-- **Twofold external expansion up to a cutoff.** Every set of at most `k` vertices
has at least twice as many neighbors outside itself, including the vacuous empty-set test.

Source: Krivelevich, [§2.3, Definition 2.4, p. 6](https://arxiv.org/pdf/1507.00205v1#page=6), the `(k,2)` expansion hypothesis. -/
@[expose] public def Expands (k : ℕ) := ∀ S : Finset V, S.card ≤ k → 2 * S.card ≤ (outside G S).card

/-- **Expansion supplies many mobile endpoints.** The rotation family of each longest
path has strictly more than `k` endpoints, since otherwise it would violate expansion.

Source: Krivelevich, [§2.3, Corollary 2.6, p. 7](https://arxiv.org/pdf/1507.00205v1#page=7). -/
public theorem many_ends {k : ℕ} (exp : Expands G k) {P : G.Walk a r} (long : Longest P) :
    k < (endpoints G P).card := by by_contra! small; exact (posa_bound G long).not_ge (exp _ small)

private lemma length_two {k : ℕ} (pos : 0 < k) (exp : Expands G k) {P : G.Walk a r}
    (long : Longest P) : 2 ≤ P.length := by
  classical
  have bound := exp {a} (by rw [card_singleton]; omega)
  simp only [card_singleton, Nat.mul_one] at bound
  obtain ⟨u, um, v, vm, ne⟩ := one_lt_card.mp bound
  have edge {z} (zm : z ∈ outside G {a}) : G.Adj a z := by
    obtain ⟨x, m, e⟩ := ((G.mem_externalNeighborSet (↑({a} : Finset V)) z).mp
      (Set.mem_toFinset.mp zm)).2
    simpa [mem_singleton.mp (show x ∈ ({a} : Finset V) from m)] using e
  let w := (edge vm).toWalk.cons (edge um).symm
  have path : w.IsPath := (edge vm).isPath_toWalk.cons
    (by simp [(edge vm).support_toWalk, (edge um).ne.symm, ne])
  have le := long.2 _ _ w path; simpa [w] using le

end Count

section Boost
variable [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- **Improvement by adding an edge.** Either the new graph is Hamiltonian or it has a
simple path strictly longer than every simple path of the original graph. This compares
the two graphs, not merely lengths within a chosen family of rotated walks.

Source: Krivelevich, [§2.3, Definition 2.7, p. 8](https://arxiv.org/pdf/1507.00205v1#page=8), boosters. -/
@[expose] public def Improves (H : SimpleGraph V) := H.IsHamiltonian ∨ ∃ x y, ∃ p : H.Walk x y,
  p.IsPath ∧ ∀ u v (q : G.Walk u v), q.IsPath → q.length < p.length

/-- **Unordered boosters.** A booster is a missing edge with distinct ends whose addition
improves the graph. It is counted once as an unordered pair, not once per choice of root,
path, rotation sequence or direction of the pair.

Source: Krivelevich, [§2.3, Definition 2.7, p. 8](https://arxiv.org/pdf/1507.00205v1#page=8). -/
public noncomputable def boosters : Finset (Sym2 V) := by
  classical exact univ.filter fun e => ¬e.IsDiag ∧ e ∉ G.edgeSet ∧ Improves G (G ⊔ fromEdgeSet {e})

/-- **Test for a specified unordered booster.** A pair is a booster precisely when its
ends differ, the edge is absent, and adjoining that edge improves the graph.

Source: Krivelevich, [§2.3, Definition 2.7, p. 8](https://arxiv.org/pdf/1507.00205v1#page=8). -/
public theorem mem_boosters (a b : V) : s(a, b) ∈ boosters G ↔
    a ≠ b ∧ ¬G.Adj a b ∧ Improves G (G ⊔ edge a b) := by
  classical simp [boosters, edge]

-- If a cycle does not span, find an edge from a vertex outside to one on the cycle,
-- open the cycle there and prepend the external vertex.
private lemma cycle_or_path {H : SimpleGraph V} (con : H.Connected) {v : V} (c : H.Walk v v)
    (cyc : c.IsCycle) :
    H.IsHamiltonian ∨ ∃ a b, ∃ p : H.Walk a b, p.IsPath ∧ p.length = c.length := by
  classical
  by_cases all : ∀ x, x ∈ c.support
  · exact Or.inl (fun _ => ⟨_, c,
      Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨cyc, all⟩⟩)
  · push Not at all; obtain ⟨x, no⟩ := all; obtain ⟨w⟩ := con x v
    obtain ⟨d, _, out, inside⟩ := w.exists_boundary_dart {u | u ∉ c.support} no (by simp)
    change d.fst ∉ c.support at out; have m : d.snd ∈ c.support := by simpa using inside
    let C := c.rotate d.snd m; have hc : C.IsCycle := cyc.rotate m
    have miss : d.fst ∉ C.dropLast.support := by
      intro h; have sub := (Walk.isSubwalk_take C (C.length - 1)).support_subset h
      exact out (by simpa only [C, Walk.mem_support_rotate_iff] using sub)
    have path : (C.dropLast.cons d.adj).IsPath := hc.isPath_dropLast.cons miss
    refine Or.inr ⟨_, _, C.dropLast.cons d.adj, path, ?_⟩
    have l : C.length = c.length := c.length_rotate ..
    rw [Walk.length_cons, Walk.length_dropLast, l]; have := cyc.three_le_length; omega

omit [Fintype V] [DecidableEq V] in
private lemma close_path {H : SimpleGraph V} {a b : V} (p : H.Walk a b) (path : p.IsPath)
    (edge : H.Adj b a) (two : 2 ≤ p.length) : (p.cons edge).IsCycle := by
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr; exact ⟨by simpa using path, by simp; omega⟩

/-- **Closing the endpoints of a longest path produces a booster.** If the graph is
connected and non-Hamiltonian and the simple path has at least two edges, its endpoints
cannot already be adjacent. Adding their edge closes a cycle, which either spans or
opens to a strictly longer path through an outside vertex.

Source: Krivelevich, [§2.3, proof of Corollary 2.6 and Definition 2.7, p. 8](https://arxiv.org/pdf/1507.00205v1#page=8). -/
public theorem endpoint_booster (con : G.Connected) (no : ¬G.IsHamiltonian) {P : G.Walk a r}
    (long : Longest P) (two : 2 ≤ P.length) : s(a, r) ∈ boosters G := by
  classical
  have ne : a ≠ r := fun eq => (Walk.not_nil_iff_lt_length.mpr (by omega))
    (long.1.nil_iff_eq.mpr eq)
  apply (mem_boosters ..).mpr; refine ⟨ne, ?_, ?_⟩
  · intro e; obtain ham | ⟨u, v, q, path, l⟩ := cycle_or_path con _ (close_path P long.1 e.symm two)
    · exact no ham
    · have le := long.2 u v q path; rw [Walk.length_cons] at l; omega
  · let H := G ⊔ edge a r; have sub : G ≤ H := le_sup_left; let p := P.mapLe sub
    have e : H.Adj r a := Or.inr ((edge_adj ..).mpr ⟨Or.inr ⟨rfl, rfl⟩, ne.symm⟩)
    have len : p.length = P.length := P.length_mapLe sub
    have cyc := close_path p (long.1.mapLe sub) e (len ▸ two)
    obtain ham | ⟨u, v, q, path, l⟩ := cycle_or_path (con.mono sub) _ cyc
    · exact Or.inl ham
    · exact Or.inr ⟨u, v, q, path, fun x y w wp => by
        have le := long.2 x y w wp; rw [Walk.length_cons, len] at l; omega⟩

omit [Fintype V] [DecidableEq V] in
private lemma longest_rev {P : G.Walk a r} (m : Longest P) : Longest P.reverse :=
  ⟨m.1.reverse, fun u v q qp => by rw [Walk.length_reverse]; exact m.2 u v q qp⟩

/-- **A two-stage rotation certificate for boosters.** In a connected non-Hamiltonian
finite graph with twofold external expansion up to $k>0$, take a longest path. More than
`k` first-stage endpoints can each serve as the new fixed vertex. For each, more than `k`
second-stage endpoints give boosters incident to it. The second set may depend on the
first vertex; no common partner set is assumed.

Source: Krivelevich, [§2.3, proof of Corollary 2.6, pp. 7–8](https://arxiv.org/pdf/1507.00205v1#page=8), fixing a new endpoint in the second round. -/
public theorem partner_sets (con : G.Connected) (no : ¬G.IsHamiltonian) {k : ℕ} (pos : 0 < k)
    (exp : Expands G k) {P : G.Walk a r} (long : Longest P) : ∀ x ∈ endpoints G P,
      ∃ T : Finset V, k < T.card ∧ ∀ y ∈ T, s(x, y) ∈ boosters G := by
  intro x xm; obtain ⟨Q, rot⟩ := (mem_endpoints G).mp xm
  have rev := longest_rev G (rot_long rot long)
  refine ⟨endpoints G Q.reverse, many_ends G exp rev, ?_⟩; intro y ym
  obtain ⟨L, step⟩ := (mem_endpoints G).mp ym; have big := rot_long step rev
  rw [Sym2.eq_swap]; exact endpoint_booster G con no big (length_two G pos exp big)

omit [Fintype V] [DecidableEq V] in
private lemma twice_bound (S : Finset (V × V)) (B : Finset (Sym2 V))
    (inside : ∀ p ∈ S, s(p.1, p.2) ∈ B) : S.card ≤ 2 * B.card := by
  classical
  let f (p : V × V) := s(p.1, p.2)
  rw [card_eq_sum_card_fiberwise (s := S) (t := B) (f := f) inside]
  calc _ ≤ ∑ _e ∈ B, 2 := by
         apply sum_le_sum; intro e _; induction e using Sym2.ind with
         | _ u v =>
           have sub : (S.filter fun p => f p = s(u, v)) ⊆ {(u, v), (v, u)} := by
             rintro ⟨i, j⟩ m; have eq := Sym2.eq_iff.mp (mem_filter.mp m).2; simp; grind
           exact (card_le_card sub).trans (card_insert_le .. |>.trans (by simp))
       _ = _ := by simp [Nat.mul_comm]

/-- **Pósa's booster bound.** For a connected non-Hamiltonian finite simple graph with
twofold external expansion up to positive `k`, twice the number of distinct unordered
boosters is at least `(k+1)²`. Thus a fractional half is never rounded down.

Source: Krivelevich, [§2.3, Corollary 2.8, p. 8](https://arxiv.org/pdf/1507.00205v1#page=8), using Pósa's rotation–extension method. -/
public theorem booster_bound (con : G.Connected) (no : ¬G.IsHamiltonian) {k : ℕ} (pos : 0 < k)
    (exp : Expands G k) : (k + 1) ^ 2 ≤ 2 * (boosters G).card := by
  classical
  let _ := con.nonempty
  obtain ⟨a, r, P, m, maxi⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have long : Longest P := ⟨m, maxi⟩
  let R := endpoints G P
  have partners := partner_sets G con no pos exp long
  let T (x : V) := if h : x ∈ R then (partners x h).choose else ∅
  have spec {x} (h : x ∈ R) : k < (T x).card ∧ ∀ y ∈ T x, s(x, y) ∈ boosters G := by
    simpa only [T, dite_eq_left h] using (partners x h).choose_spec
  let S := R.biUnion fun x => (T x).image (Prod.mk x)
  have upper : S.card ≤ 2 * (boosters G).card := by
    apply twice_bound; rintro ⟨x, y⟩ m; obtain ⟨z, zm, im⟩ := mem_biUnion.mp m
    obtain ⟨v, vm, eq⟩ := mem_image.mp im; obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact (spec zm).2 _ vm
  have count : S.card = ∑ x ∈ R, (T x).card := by
    change (R.biUnion _).card = _
    rw [card_biUnion]
    · apply sum_congr rfl; intro x _; exact card_image_of_injective _ (Prod.mk_right_injective x)
    intro x _ y _ ne; apply Finset.disjoint_left.mpr; rintro p pm qm
    obtain ⟨_, _, rfl⟩ := mem_image.mp pm; obtain ⟨_, _, eq⟩ := mem_image.mp qm
    exact ne (congrArg Prod.fst eq).symm
  have low : ∑ _x ∈ R, (k + 1) ≤ ∑ x ∈ R, (T x).card :=
    Finset.sum_le_sum (f := fun _ => k + 1) (g := fun x => (T x).card) fun x m => (spec m).1
  have enough : k + 1 ≤ R.card := many_ends G exp long
  rw [← count] at low; simp only [sum_const, nsmul_eq_mul] at low; rw [pow_two]
  exact (Nat.mul_le_mul_right _ enough).trans (low.trans upper)

end Boost

section Replay
variable [DecidableEq V] [DecidableRel G.Adj]

/-- **Perform one certified pivot.** Return the new mobile endpoint together with the
new walk, or `none` if the proposed pivot is not on the current walk or is not adjacent
to its mobile endpoint. A pivot immediately following that endpoint is a legal no-op.

Source: Krivelevich, [§2.3, Fig. 2, p. 7](https://arxiv.org/pdf/1507.00205v1#page=7), for the rotation; this implementation uses the first visit to the pivot. -/
@[expose] public def turnAt (p : G.Walk a r) (v : V) : Option (Σ x, G.Walk x r) :=
  if h : v ∈ p.support ∧ G.Adj a v then
    let pre := p.takeUntil v h.1
    let post := p.dropUntil v h.1
    some ⟨pre.penultimate, pre.dropLast.reverse.append (post.cons h.2)⟩
  else none

private lemma turnAt_sound {P : G.Walk a r} {h : V} {Q : G.Walk h r} (rot : Rotated P Q)
    {v : V} {z : Σ x, G.Walk x r} (ok : turnAt Q v = some z) : Rotated P z.2 := by
  unfold turnAt at ok
  split at ok
  · rename_i hv
    let p := Q.takeUntil v hv.1; let q := Q.dropUntil v hv.1
    have old : G.Adj p.penultimate v := p.adj_penultimate (Walk.not_nil_of_ne hv.2.ne)
    have eq : p.dropLast.append (q.cons old) = Q := by
      rw [← Walk.concat_append, Walk.concat_dropLast]; exact Q.take_spec hv.1
    cases ok; exact .turn p.dropLast q old hv.2 (eq.symm ▸ rot)
  · contradiction

/-- **Replay a rotation certificate.** The certificate lists pivots in order. An empty
list returns the given walk; failure at any pivot rejects the whole sequence. Keeping
the full walk is necessary because future rotations depend on the current vertex order.

Source: Krivelevich, [§2.3, p. 7](https://arxiv.org/pdf/1507.00205v1#page=7), for iterated rotations; the certificate interface is derived here. -/
@[expose] public def replay : {a : V} → G.Walk a r → List V → Option (Σ x, G.Walk x r)
  | a, p, [] => some ⟨a, p⟩
  | _, p, v :: vs => (turnAt p v).bind fun z => replay z.2 vs

private lemma replay_from {P : G.Walk a r} (vs : List V) {x : V} (Q : G.Walk x r)
    (h : Rotated P Q) {z : Σ y, G.Walk y r} (ok : replay Q vs = some z) : Rotated P z.2 := by
  induction vs generalizing x with
  | nil => cases ok; exact h
  | cons v vs ih =>
    rw [replay] at ok; cases eq : turnAt Q v with
    | none => simp [eq] at ok
    | some u => exact ih u.2 (turnAt_sound h eq) (by simpa [eq] using ok)

/-- **Accepted replay witnesses a reachable endpoint.** The returned walk belongs to the
formal rotation family and its vertex list is a permutation of the original list.

Source: Krivelevich, [§2.3, p. 7](https://arxiv.org/pdf/1507.00205v1#page=7), the rotation family and its fixed vertex set. -/
public theorem replay_sound (P : G.Walk a r) (vs : List V) {z : Σ y, G.Walk y r}
    (ok : replay P vs = some z) : Rotated P z.2 ∧ z.2.support.Perm P.support :=
  let h := replay_from vs P .start ok; ⟨h, support_perm h⟩

end Replay

section ExpansionCheck
variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Finite expansion test.** Enumerate vertex subsets and check their external
neighborhoods. This reference test is meant for small graphs; it does not assume that
minimum degree alone verifies expansion for sets of size greater than one.

Source: Krivelevich, [§2.3, Corollary 2.8, p. 8](https://arxiv.org/pdf/1507.00205v1#page=8), for the expansion assumption; the exhaustive test is derived here. -/
@[expose] public def checkExpansion (k : ℕ) : Bool := decide (∀ S : Finset V, S.card ≤ k →
  2 * S.card ≤ (univ.filter fun y => y ∉ S ∧ ∃ x ∈ S, G.Adj x y).card)

/-- **Correctness of the finite expansion test.** Acceptance is equivalent to twofold
external expansion up to the supplied cutoff. Expansion is needed to deduce more than
$k$ endpoints, not for the strict neighborhood bound on a longest path.

Source: Krivelevich, [§2.3, pp. 7–8](https://arxiv.org/pdf/1507.00205v1#page=8), expansion; the verification is derived here. -/
public theorem checkExpansion_spec (k : ℕ) : checkExpansion G k = true ↔ Expands G k := by
  rw [checkExpansion, decide_eq_true_eq]; apply forall_congr'; intro S; apply imp_congr_right
  intro _; have eq : outside G S = univ.filter (fun y => y ∉ S ∧ ∃ x ∈ S, G.Adj x y) := by
    ext y
    simp only [outside, Set.mem_toFinset, mem_externalNeighborSet, Finset.mem_coe,
      mem_filter, mem_univ, true_and]
  rw [eq]

end ExpansionCheck
end SimpleGraph.Posa
