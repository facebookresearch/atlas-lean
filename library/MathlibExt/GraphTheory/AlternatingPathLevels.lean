/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matching.BergeLemma
public import Mathlib.Data.ENat.Lattice

/-!
# Levels and tenacity of alternating paths

Levels take values in the extended naturals, so an absent parity and the absence of all
augmenting paths need no exceptional numerical convention. Edge positions are zero-based: the
first edge of a path from a free vertex is unmatched, and odd positions are matched.
-/

public section

namespace MathlibExt.Combinatorics.Matching

open SimpleGraph MetaMathlibExt

variable {V : Type*} {G : SimpleGraph V} (M : G.Subgraph)

/-- **Alternating path from a missed vertex.**
For a subgraph $M$ of a simple graph $G$, a vertex is missed if it lies outside $V(M)$.
When $M$ is a matching, these are exactly the vertices incident to no matched edge. The path
starts at a missed vertex, repeats no vertex, and has an edge in $M$ exactly at the odd
positions, numbered from zero. The empty path at a missed vertex is allowed.

Source: V. V. Vazirani, *A Proof of the MV Matching Algorithm*,
[§3, Definition 3.2, pp. 8–9](https://arxiv.org/pdf/2012.03582v1#page=8). -/
@[expose] def IsFreeAlternatingPath {u v : V} (p : G.Walk u v) : Prop :=
  u ∉ M.verts ∧ p.IsPath ∧ ∀ (i : ℕ) (hi : i < p.edges.length), p.edges[i] ∈ M.edgeSet ↔ i % 2 = 1

/-- **Even and odd levels of a vertex.**
For a subgraph $M$ of a simple graph $G$, the chosen level of $v$ is the shortest length of a
simple alternating path of the specified parity from a vertex outside $V(M)$ to $v$, or
infinity if there is no such path. For a matching, vertices outside $V(M)$ are precisely those
incident to no matched edge. The parity flag is false for even and true for odd.

Source: V. V. Vazirani, *A Proof of the MV Matching Algorithm*,
[§3, Definition 3.2, pp. 8–9](https://arxiv.org/pdf/2012.03582v1#page=8). -/
@[expose] noncomputable def alternatingLevel (odd : Bool) (v : V) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ (u : V) (p : G.Walk u v), IsFreeAlternatingPath M p ∧
    p.length % 2 = odd.toNat ∧ p.length = n), (n : ℕ∞)

/-- **Minimum and maximum alternating levels.** The two entries are respectively the minimum
and the maximum of the even and odd levels of a vertex, with infinity ordered above every
finite length.

Source: V. V. Vazirani, *A Proof of the MV Matching Algorithm*,
[§3, Definition 3.3, p. 9](https://arxiv.org/pdf/2012.03582v1#page=9). Vazirani defines the range
when at least one parity is reachable; here both entries are infinite when neither is reachable. -/
@[expose] noncomputable def alternatingLevelRange (v : V) : ℕ∞ × ℕ∞ :=
  (min (alternatingLevel M false v) (alternatingLevel M true v),
    max (alternatingLevel M false v) (alternatingLevel M true v))

/-- **Outer and inner vertices.** A vertex is outer for the even parity and inner for the odd
parity when its minimum alternating level is a finite length of that parity.

Source: V. V. Vazirani, *A Proof of the MV Matching Algorithm*,
[§3, Definition 3.4, p. 9](https://arxiv.org/pdf/2012.03582v1#page=9). -/
@[expose] def HasMinLevelParity (v : V) (odd : Bool) : Prop :=
  ∃ n : ℕ, (alternatingLevelRange M v).1 = n ∧ n % 2 = odd.toNat

/-- **Tenacity of a vertex.** The sum of its even and odd alternating levels, infinite if
either is infinite.

Source: V. V. Vazirani, *A Proof of the MV Matching Algorithm*,
[§3, Definition 3.6, p. 10](https://arxiv.org/pdf/2012.03582v1#page=10). -/
@[expose] noncomputable def vertexTenacity (v : V) : ℕ∞ :=
  alternatingLevel M false v + alternatingLevel M true v

/-- **Predecessor on a minimum-level path.** A vertex $u$ is a predecessor of $v$ if a nonempty
alternating path from a missed vertex to $v$ has minimum level length and penultimate vertex $u$.

Source: V. V. Vazirani, *A Proof of the MV Matching Algorithm*,
[§3, Definition 3.8, p. 10](https://arxiv.org/pdf/2012.03582v1#page=10). -/
@[expose] def IsLevelPredecessor (u v : V) : Prop := ∃ (s : V) (p : G.Walk s v),
  IsFreeAlternatingPath M p ∧ 0 < p.length ∧ (p.length : ℕ∞) = (alternatingLevelRange M v).1 ∧
    p.penultimate = u

/-- **Prop edge in the alternating-path search.** A graph edge is a prop if one of its endpoints
immediately precedes the other on a path realizing the latter's minimum level.

Source: V. V. Vazirani, *A Proof of the MV Matching Algorithm*,
[§3, Definition 3.8, p. 10](https://arxiv.org/pdf/2012.03582v1#page=10). -/
@[expose] def IsLevelProp (u v : V) : Prop :=
  IsLevelPredecessor M u v ∨ IsLevelPredecessor M v u

/-- **Bridge in the alternating-path search.** An edge is a bridge of the alternating-path
search if neither endpoint is a predecessor of the other; this does not refer to disconnection
after deleting the edge.

Source: V. V. Vazirani, *A Proof of the MV Matching Algorithm*,
[§3, Definition 3.8, p. 10](https://arxiv.org/pdf/2012.03582v1#page=10). -/
@[expose] def IsAlternatingBridge (u v : V) : Prop :=
  G.Adj u v ∧ ¬IsLevelProp M u v

/-- **Tenacity of a matching-search edge.**
For a subgraph $M$ of a simple graph $G$, assign a value to every pair of vertices $u,v$.
If $uv\in E(M)$, the value is one plus the sum of their odd levels; otherwise it is one plus
the sum of their even levels. When $M$ is a matching and $uv\in E(G)$, this is the tenacity
of the edge, including when it is a bridge of the alternating-path search.

Source: V. V. Vazirani, *A Proof of the MV Matching Algorithm*,
[§3, Definition 3.6, p. 10](https://arxiv.org/pdf/2012.03582v1#page=10). -/
@[expose] noncomputable def edgeTenacity (u v : V) : ℕ∞ := by
  classical exact if M.Adj u v then alternatingLevel M true u + alternatingLevel M true v + 1
    else alternatingLevel M false u + alternatingLevel M false v + 1

private theorem level_le {u v : V} {p : G.Walk u v} (h : IsFreeAlternatingPath M p) {b : Bool}
    (hb : p.length % 2 = b.toNat) : alternatingLevel M b v ≤ p.length :=
  iInf_le_of_le p.length (iInf_le _ ⟨u, p, h, hb, rfl⟩)

private theorem le_level {v : V} {b : Bool} {z : ℕ∞}
    (h : ∀ (u : V) (p : G.Walk u v), IsFreeAlternatingPath M p → p.length % 2 = b.toNat →
      z ≤ p.length) : z ≤ alternatingLevel M b v := by
  apply le_iInf; intro n; apply le_iInf; rintro ⟨u, p, hp, hb, rfl⟩; exact h u p hp hb

/-- **Finite bounds on alternating levels.** A parity level of a vertex is at most $n$ exactly
when a simple alternating path of that parity from a missed vertex reaches it in at most $n$
edges.

Source: V. V. Vazirani, *A Proof of the MV Matching Algorithm*,
[§3, Definition 3.2, pp. 8–9](https://arxiv.org/pdf/2012.03582v1#page=8). -/
theorem alternatingLevel_le_nat_iff (b : Bool) (v : V) (n : ℕ) :
    alternatingLevel M b v ≤ n ↔ ∃ (s : V) (p : G.Walk s v),
      IsFreeAlternatingPath M p ∧ p.length % 2 = b.toNat ∧ p.length ≤ n := by
  rw [← ENat.lt_natCast_add_one_iff]
  simp only [alternatingLevel, iInf_lt_iff, ENat.lt_natCast_add_one_iff, Nat.cast_le]
  constructor
  · rintro ⟨m, ⟨s, p, hp, hpar, rfl⟩, hlen⟩; exact ⟨s, p, hp, hpar, hlen⟩
  · rintro ⟨s, p, hp, hpar, hlen⟩; exact ⟨p.length, ⟨s, p, hp, hpar, rfl⟩, hlen⟩

private theorem matched_pos {s v : V} {p : G.Walk s v} (hp : IsFreeAlternatingPath M p)
    {i : ℕ} (hi : i < p.length) : M.Adj (p.getVert i) (p.getVert (i + 1)) ↔ i % 2 = 1 := by
  have H := hp.2.2 i (by simpa using hi)
  rwa [p.getElem_edges] at H

private theorem matched_last {s v : V} {p : G.Walk s v} (hp : IsFreeAlternatingPath M p)
    (hn : 0 < p.length) : M.Adj p.penultimate v ↔ p.length % 2 = 0 := by
  have H := matched_pos M hp (i := p.length - 1) (by omega)
  rw [Nat.sub_add_cancel hn, p.getVert_length] at H
  change M.Adj p.penultimate v ↔ _ at H
  exact H.trans (by omega)

/-- **Parity of a predecessor edge.** If $u$ is a predecessor of $v$, then $uv$ is matched
exactly when $v$ is outer, and is unmatched exactly when $v$ is inner.

Source: V. V. Vazirani, *A Proof of the MV Matching Algorithm*,
[§3, Definition 3.8, p. 10](https://arxiv.org/pdf/2012.03582v1#page=10). -/
theorem levelPredecessor_parity {u v : V} (h : IsLevelPredecessor M u v) :
    (M.Adj u v ↔ HasMinLevelParity M v false) ∧ (¬ M.Adj u v ↔ HasMinLevelParity M v true) := by
  obtain ⟨s, p, hp, hn, he, rfl⟩ := h
  have H := matched_last M hp hn
  have parity (b : Bool) : HasMinLevelParity M v b ↔ p.length % 2 = b.toNat := by
    constructor
    · rintro ⟨n, hn, hb⟩; exact ENat.natCast_inj.mp (he.trans hn) ▸ hb
    · intro hb; exact ⟨p.length, he.symm, hb⟩
  rw [parity, parity, H]; simp

private theorem odd_extend {u v s : V} (hm : M.IsMatching) (huv : M.Adj u v)
    (p : G.Walk s u) (hp : IsFreeAlternatingPath M p) (ho : p.length % 2 = 1) :
    IsFreeAlternatingPath M (p.concat (M.adj_sub huv)) := by
  have hfree := hp.1
  have neq : u ≠ v := (M.adj_sub huv).ne
  have fresh : v ∉ p.support := by
    intro hv
    obtain ⟨j, hj, hjl⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hj0 : j ≠ 0 := by rintro rfl; rw [p.getVert_zero] at hj; exact hfree (hj ▸ huv.snd_mem)
    have hjlt : j < p.length := lt_of_le_of_ne hjl (by
      rintro rfl; exact neq (p.getVert_length.symm.trans hj))
    have unique {i k : ℕ} (hi : i ≤ p.length) (hk : k ≤ p.length)
        (he : p.getVert i = p.getVert k) : i = k :=
      hp.2.1.getVert_injOn hi hk he
    by_cases odd : j % 2 = 1
    · have hadj := (matched_pos M hp hjlt).mpr odd
      rw [hj] at hadj
      have eq := hm.eq_of_adj_left huv.symm hadj
      have idx := unique (i := p.length) (k := j + 1) le_rfl (by omega) (p.getVert_length.trans eq)
      omega
    · have hadj := (matched_pos M hp (i := j - 1) (by omega)).mpr (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j), hj] at hadj
      have eq := hm.eq_of_adj_left huv.symm hadj.symm
      have idx := unique (i := p.length) (k := j - 1) le_rfl (by omega) (p.getVert_length.trans eq)
      omega
  refine ⟨hfree, (Walk.isPath_concat _).mpr ⟨hp.2.1, fresh⟩, ?_⟩
  simp only [Walk.edges_concat, List.concat_eq_append]
  intro i hi
  by_cases h : i < p.edges.length
  · rw [List.getElem_append_left h]; exact hp.2.2 _ _
  · have eq : i = p.edges.length := by
      simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    simp [List.getElem_append_right, Subgraph.mem_edgeSet, huv, ho]

private theorem even_shorten {u v s : V} (hm : M.IsMatching) (huv : M.Adj u v)
    (p : G.Walk s v) (hp : IsFreeAlternatingPath M p) (he : p.length % 2 = 0) :
    ∃ q : G.Walk s u, IsFreeAlternatingPath M q ∧ q.length % 2 = 1 ∧ q.length + 1 = p.length := by
  have hn : 0 < p.length := by
    by_contra! h
    have eq := Walk.Nil.eq (Walk.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h))
    exact hp.1 (eq ▸ huv.snd_mem)
  have eq := hm.eq_of_adj_left huv.symm ((matched_last M hp hn).mpr he).symm
  subst u
  refine ⟨p.dropLast, ⟨hp.1, hp.2.1.dropLast, ?_⟩, ?_, ?_⟩
  · simp only [Walk.edges_dropLast]
    intro i hi
    rw [List.getElem_dropLast hi]; exact hp.2.2 _ _
  all_goals rw [Walk.length_dropLast]; omega

private theorem level_succ {u v : V} (hm : M.IsMatching) (huv : M.Adj u v) :
    alternatingLevel M false v = alternatingLevel M true u + 1 := by
  apply le_antisymm
  · unfold alternatingLevel
    rw [ENat.iInf_add]
    apply le_iInf; intro n; rw [ENat.iInf_add]; apply le_iInf
    rintro ⟨s, p, hp, ho, rfl⟩
    have he := odd_extend M hm huv p hp ho
    have h := level_le M he (b := false) (by
      simp only [Walk.length_concat, Bool.toNat_false]
      change p.length % 2 = 1 at ho; omega)
    change alternatingLevel M false v ≤ (p.length : ℕ∞) + 1
    simpa only [Walk.length_concat, Nat.cast_add, Nat.cast_one] using h
  · apply le_level M; intro s p hp he
    obtain ⟨q, hq, ho, len⟩ := even_shorten M hm huv p hp he
    rw [← len, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (level_le M hq (b := true) ho) _

/-- **Equal tenacity across a matched edge.** For a matched edge $uv$, the even level of each
endpoint equals one plus the odd level of its partner. Both vertices and the edge have the
same tenacity, including when that value is infinite.

Source: V. V. Vazirani, *A Proof of the MV Matching Algorithm*,
[§5, Lemma 5.2, p. 20](https://arxiv.org/pdf/2012.03582v1#page=20). -/
theorem matched_edge_levels_and_tenacity (hm : M.IsMatching) {u v : V} (huv : M.Adj u v) :
    alternatingLevel M false v = alternatingLevel M true u + 1 ∧
    alternatingLevel M false u = alternatingLevel M true v + 1 ∧
    vertexTenacity M u = vertexTenacity M v ∧ vertexTenacity M v = edgeTenacity M u v := by
  have h := level_succ M hm huv
  have h' := level_succ M hm huv.symm
  refine ⟨h, h', ?_, ?_⟩ <;>
    simp only [vertexTenacity, edgeTenacity, ite_eq_left huv, h, h'] <;> ac_rfl

variable [Fintype V]

open Classical in
private theorem missed_iff (hm : M.IsMatching) (v : V) :
    v ∉ M.verts ↔ ∀ e ∈ M.edgeSet.toFinset, v ∉ e := by
  simp [hm.verts_eq_biUnion_edgeSet]

open Classical in
private theorem augmenting_iff (hm : M.IsMatching) {s v : V} (p : G.Walk s v) :
    IsAugmentingWalk M.edgeSet.toFinset p ↔
      IsFreeAlternatingPath M p ∧ v ∉ M.verts ∧ p.length % 2 = 1 := by
  classical
  constructor
  · rintro ⟨hne, hs, hfr, hvr, chain, hn⟩
    have free := (missed_iff M hm s).mpr hfr
    have target := (missed_iff M hm v).mpr hvr
    have route : IsFreeAlternatingPath M p := by
      refine ⟨free, (Walk.isPath_def _).mpr hs, ?_⟩
      intro i
      induction i with
      | zero =>
        intro hi
        rw [p.getElem_edges, p.getVert_zero]
        simpa using (fun h ↦ free (M.edge_vert h) : ¬ M.Adj s (p.getVert 1))
      | succ i ih =>
        intro hi
        have last := ih (by omega)
        have rel := chain.getElem i hi
        simp only [Set.mem_toFinset] at rel
        have parity : (i + 1) % 2 = 1 ↔ ¬ i % 2 = 1 := by omega
        rw [parity, ← last]; tauto
    refine ⟨route, target, ?_⟩
    have h := matched_last M route hn
    by_contra! hodd
    exact target ((h.mpr (by omega)).snd_mem)
  · rintro ⟨route, target, odd⟩
    have hn : 0 < p.length := by omega
    have hne : s ≠ v := fun eq ↦
      (Nat.ne_of_gt hn) (Walk.length_eq_zero_iff.mpr (route.2.1.nil_iff_eq.mpr eq))
    refine ⟨hne, route.2.1.support_nodup,
      (missed_iff M hm s).mp route.1, (missed_iff M hm v).mp target, ?_, hn⟩
    apply List.isChain_iff_getElem.mpr
    intro i hi
    simp only [Set.mem_toFinset, route.2.2]
    intro h
    have iff := iff_of_eq h
    omega

open Classical in
/-- **Free-vertex tenacity and the shortest augmenting path.**
Let $M$ be a matching of a finite simple graph $G$. At each missed vertex $v$ the even level
is zero and the tenacity is the length of a shortest augmenting path ending at $v$.
The shortest augmenting path length in the graph is the minimum tenacity over the missed
vertices. An empty family of paths or of missed vertices has minimum infinity.

Source: V. V. Vazirani, *A Proof of the MV Matching Algorithm*,
[§3, Notation 3.1, Definitions 3.2 and 3.6, pp. 8–10](https://arxiv.org/pdf/2012.03582v1#page=8),
for the free-vertex and global shortest-length identities following Definition 3.2. -/
theorem free_tenacity_shortest_augmenting (hm : M.IsMatching) :
    (∀ v ∉ M.verts, alternatingLevel M false v = 0 ∧ vertexTenacity M v =
      ⨅ (s : V) (p : G.Walk s v) (_ : IsAugmentingWalk M.edgeSet.toFinset p), (p.length : ℕ∞)) ∧
    (⨅ (v : V) (s : V) (p : G.Walk s v) (_ : IsAugmentingWalk M.edgeSet.toFinset p),
      (p.length : ℕ∞)) =
      ⨅ (v : V) (_ : v ∉ M.verts), vertexTenacity M v := by
  classical
  have endval (v : V) (hv : v ∉ M.verts) : alternatingLevel M false v = 0 ∧ vertexTenacity M v =
      ⨅ (s : V) (p : G.Walk s v) (_ : IsAugmentingWalk M.edgeSet.toFinset p), (p.length : ℕ∞) := by
    have zero : alternatingLevel M false v = 0 := by
      apply le_antisymm _ zero_le
      exact level_le M (p := .nil (u := v)) ⟨hv, Walk.IsPath.nil, by simp⟩ rfl
    refine ⟨zero, ?_⟩
    rw [vertexTenacity, zero, zero_add]
    apply le_antisymm
    · apply le_iInf; intro s; apply le_iInf; intro p; apply le_iInf; intro h
      obtain ⟨route, _, odd⟩ := (augmenting_iff M hm p).mp h
      exact level_le M route (b := true) odd
    · apply le_level M; intro s p route hodd
      exact iInf_le_of_le s (iInf_le_of_le p (iInf_le _
        ((augmenting_iff M hm p).mpr ⟨route, hv, hodd⟩)))
  refine ⟨endval, le_antisymm ?_ ?_⟩
  · apply le_iInf; intro v; apply le_iInf; intro hv
    rw [(endval v hv).2]; apply iInf_le
  · apply le_iInf; intro v; apply le_iInf; intro s; apply le_iInf; intro p; apply le_iInf; intro h
    have hv := ((augmenting_iff M hm p).mp h).2.1
    apply iInf_le_of_le v; apply iInf_le_of_le hv
    rw [(endval v hv).2]; exact iInf_le_of_le s (iInf_le_of_le p (iInf_le _ h))

end MathlibExt.Combinatorics.Matching
