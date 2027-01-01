/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.KonigMatchingCover
public import MathlibExt.Combinatorics.Matching.MaximumMatching
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Basic.Finite.Sum

/-!
# All minimum vertex covers of a bipartite graph

Reverse membership on the left side `L` of a bipartition: replace a vertex set `C` by the symmetric
difference `L ∆ C`, which records absence from `C` on the left and membership in `C` on the right.
Applying this twice recovers `C`. In these left-reversed coordinates, for a finite graph and a
maximum matching, minimum covers are exactly the forward-closed sets in an alternating reachability
graph that include all exposed left vertices and exclude all exposed right vertices. The matching
need not be perfect.

The complementary choices on the two sides are those of the classical bipartite cover description in
N. Kita, *The Dulmage–Mendelsohn Decomposition for b-Matchings*,
[§2, Theorem 2.9, p. 4](https://arxiv.org/pdf/1606.08246v1#page=4).
-/

namespace SimpleGraph.CoverLattice

open MathlibExt.Combinatorics.Matching Relation
variable {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} {C : Set V}

private lemma endpoint (cov : G.IsVertexCover C) (e : M.edgeSet) : ∃ v : C, v.val ∈ e.val := by
  obtain ⟨⟨x, y⟩, h⟩ := e
  rcases cov (M.adj_sub (Subgraph.mem_edgeSet.mp h)) with hx | hy
  · exact ⟨⟨x, hx⟩, Sym2.mem_mk_left ..⟩
  · exact ⟨⟨y, hy⟩, Sym2.mem_mk_right ..⟩

private noncomputable def pick (cov : G.IsVertexCover C) (e : M.edgeSet) : C :=
  (endpoint cov e).choose
private lemma edge_at (hm : M.IsMatching) {v : V} {e : M.edgeSet} (inEdge : v ∈ e.val) :
    ∃ hv : v ∈ M.verts, hm.toEdge ⟨v, hv⟩ = e := by
  obtain ⟨⟨x, y⟩, h⟩ := e; have adj := Subgraph.mem_edgeSet.mp h
  rcases Sym2.mem_iff.mp inEdge with rfl | rfl
  · exact ⟨adj.fst_mem, hm.toEdge_eq_of_adj adj⟩
  · exact ⟨adj.snd_mem, (hm.toEdge_eq_of_adj adj.symm).trans (Subtype.ext Sym2.eq_swap)⟩

private lemma pick_inj (hm : M.IsMatching) (cov : G.IsVertexCover C) :
    Function.Injective (pick (M := M) cov) := by
  intro e f eq
  obtain ⟨he, a⟩ := edge_at hm (e := e) (v := (pick cov e).val) (endpoint cov e).choose_spec
  obtain ⟨hf, b⟩ := edge_at hm (e := f) (v := (pick cov e).val) (eq ▸ (endpoint cov f).choose_spec)
  exact a.symm.trans b

private lemma weak [Finite V] (hm : M.IsMatching) (hc : G.IsVertexCover C) :
    M.edgeSet.ncard ≤ C.ncard := by
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective _ (pick_inj hm hc)

private lemma tight_iff [Finite V] (hm : M.IsMatching) (cov : G.IsVertexCover C) :
    M.edgeSet.ncard = C.ncard ↔ C ⊆ M.verts ∧ ∀ x y, M.Adj x y → x ∈ C → y ∉ C := by
  classical
  let f := pick (M := M) cov
  have inj : Function.Injective f := pick_inj hm cov
  have card : M.edgeSet.ncard = C.ncard ↔ Function.Surjective f := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact ⟨fun h => ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj, h⟩).2,
      fun h => Nat.card_eq_of_bijective f ⟨inj, h⟩⟩
  rw [card]; constructor
  · intro sur; constructor
    · intro v hv; obtain ⟨e, h⟩ := sur ⟨v, hv⟩
      obtain ⟨inM, _⟩ := edge_at hm (e := e) (v := (f e).val) (endpoint cov e).choose_spec
      simpa [h] using inM
    · intro x y edge hx hy
      obtain ⟨a, ha⟩ := sur ⟨x, hx⟩; obtain ⟨b, hb⟩ := sur ⟨y, hy⟩
      have ax : x ∈ a.val := by
        simpa only [ha] using (show (f a).val ∈ a.val from (endpoint cov a).choose_spec)
      have by' : y ∈ b.val := by
        simpa only [hb] using (show (f b).val ∈ b.val from (endpoint cov b).choose_spec)
      obtain ⟨_, ea⟩ := edge_at hm ax; obtain ⟨_, eb⟩ := edge_at hm by'
      have ab : a = b := ea.symm.trans ((hm.toEdge_eq_toEdge_of_adj edge).trans eb)
      exact edge.ne (congrArg Subtype.val (ha.symm.trans ((congrArg f ab).trans hb)))
  · rintro ⟨sub, one⟩ ⟨x, hx⟩; obtain ⟨y, adj, _⟩ := hm (sub hx)
    let e : M.edgeSet := ⟨s(x, y), adj⟩
    refine ⟨e, Subtype.ext ?_⟩; have inc : (f e).val ∈ s(x, y) := (endpoint cov e).choose_spec
    exact (Sym2.mem_iff.mp inc).resolve_right (fun eq => one x y adj hx (eq ▸ (f e).prop))

private lemma max_min [Finite V] {L : Set V} (bip : G.IsBipartiteWith L Lᶜ)
    (hm : IsMaximumMatching G M) :
    (M.edgeSet.ncard : ℕ∞) = G.vertexCoverNum := by
  obtain ⟨N, K, hn, hk, eq⟩ :=
    MathlibExt.Combinatorics.SimpleGraph.KonigMatchingCoverWanted.konig_matching_cover_general
      G bip.isBipartite
  obtain ⟨S, sz, hs⟩ := G.vertexCoverNum_exists; have w := weak hm.1 hs
  have w' := hm.2 _ hn; rw [eq] at w'
  have cmp := hk.vertexCoverNum_le
  rw [← sz, ← Set.coe_ncard_eq_encard S, ← Set.coe_ncard_eq_encard K] at cmp
  rw [← sz, ← Set.coe_ncard_eq_encard S]
  exact_mod_cast w.antisymm ((show S.ncard ≤ K.ncard by exact_mod_cast cmp).trans w')

/-- **Alternating implications for a bipartite cover.** Start with one side $L$ and a
matching $M$. Direct every graph edge from $L$ to its complement; also direct every
matched edge back from the complement to $L$. Thus matched edges can be traversed both ways.

Source: Bérczi, Iwata, Kato and Yamaguchi, [*Making Bipartite Graphs DM-irreducible*, §2.2, p. 5](https://arxiv.org/pdf/1612.08828v2#page=6),
for the auxiliary graph of a maximum matching in the Dulmage–Mendelsohn decomposition. -/
@[expose] public def arc (L : Set V) (M : G.Subgraph) (x y : V) : Prop :=
  (x ∈ L ∧ G.Adj x y) ∨ (x ∉ L ∧ M.Adj x y)

open scoped symmDiff

private abbrev reach (L : Set V) (M : G.Subgraph) := ReflTransGen (arc L M)

/-- **Forward-closed choices respecting exposed vertices.** An admissible set contains
every unmatched left vertex, excludes every unmatched right vertex, and is closed under
alternating reachability. Both exposed-vertex conditions matter for nonperfect matchings.

Source: Bérczi et al., [§2.2, p. 5](https://arxiv.org/pdf/1612.08828v2#page=6) and
Kita, [§2, Theorem 2.9, p. 4](https://arxiv.org/pdf/1606.08246v1#page=4), for normalized choices. -/
@[expose] public def Admissible (L : Set V) (M : G.Subgraph) (U : Set V) : Prop :=
  (∀ v, v ∈ L → v ∉ M.verts → v ∈ U) ∧ (∀ v, v ∉ L → v ∉ M.verts → v ∉ U) ∧
    ∀ x y, ReflTransGen (arc L M) x y → x ∈ U → y ∈ U

private lemma closed_gen {r : V → V → Prop} {U : Set V} (h : ∀ x y, r x y → x ∈ U → y ∈ U) :
    ∀ x y, ReflTransGen r x y → x ∈ U → y ∈ U := by
  intro x y p; induction p with
  | refl => exact id
  | tail _ step ih => exact fun hx => h _ _ step (ih hx)

/-- **Classification of all minimum bipartite vertex covers.** For a finite
bipartite graph with the indicated left side and any maximum matching, a set is a cover of
minimum size exactly when its left-reversed coordinates are admissible for the alternating
implications.

Sources:
- Dulmage and Mendelsohn, *Coverings of Bipartite Graphs* (1958),
  [Theorems 10–11, pp. 525–528](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00045569#page=9),
  describe minimum covers by complementary choices of blocks: a choice covers the whole graph
  exactly when it leaves no cross-block edge uncovered.
- Dulmage and Mendelsohn's classical cover classification, stated via normalized ideals in Kita,
  [§2, Theorem 2.9, p. 4](https://arxiv.org/pdf/1606.08246v1#page=4); auxiliary graph in Bérczi
  et al., [§2.2, p. 5](https://arxiv.org/pdf/1612.08828v2#page=6). -/
public theorem minimum_iff_admissible [Finite V] {L : Set V} (bip : G.IsBipartiteWith L Lᶜ)
    (hm : IsMaximumMatching G M) (C : Set V) :
    G.IsVertexCover C ∧ C.encard = G.vertexCoverNum ↔ Admissible L M (L ∆ C) := by
  classical
  have size : C.encard = G.vertexCoverNum ↔ M.edgeSet.ncard = C.ncard := by
    rw [← max_min bip hm, ← Set.coe_ncard_eq_encard C, Nat.cast_inj]; exact eq_comm
  rw [size]; constructor
  · rintro ⟨cov, eq⟩; obtain ⟨sub, one⟩ := (tight_iff hm.1 cov).mp eq
    refine ⟨?_, ?_, closed_gen ?_⟩
    · intro v left free; simpa [Set.mem_symmDiff, left] using (fun mem => free (sub mem))
    · intro v right free; simpa [Set.mem_symmDiff, right] using (fun mem => free (sub mem))
    · intro x y step hx; rcases step with ⟨left, e⟩ | ⟨right, e⟩
      · have ry : y ∉ L := bip.mem_of_mem_adj left e
        simp [Set.mem_symmDiff, left] at hx
        simpa [Set.mem_symmDiff, ry] using (cov e).resolve_left hx
      · have ly : y ∈ L := bip.symm.mem_of_mem_adj right (M.adj_sub e)
        simp [Set.mem_symmDiff, right] at hx
        simpa [Set.mem_symmDiff, ly] using one _ _ e hx
  · rintro ⟨left, right, closed⟩
    have cov : G.IsVertexCover C := by
      have side {x y : V} (l : x ∈ L) (e : G.Adj x y) : x ∈ C ∨ y ∈ C := by
        by_cases c : x ∈ C
        · exact .inl c
        have ry : y ∉ L := bip.mem_of_mem_adj l e
        have yes := closed _ _ (.single (.inl ⟨l, e⟩)) (by simp [Set.mem_symmDiff, l, c])
        exact .inr (by simpa [Set.mem_symmDiff, ry] using yes)
      intro x y e; rcases bip.mem_of_adj e with ⟨l, _⟩ | ⟨_, l⟩
      · exact side l e
      · exact (side l e.symm).symm
    refine ⟨cov, (tight_iff hm.1 cov).mpr ⟨?_, ?_⟩⟩
    · intro x xc; by_contra free; by_cases l : x ∈ L
      · have h := left x l free; simp [Set.mem_symmDiff, l, xc] at h
      · exact right x l free (by simp [Set.mem_symmDiff, l, xc])
    · intro x y e xc yc
      have no {x y : V} (r : x ∉ L) (e : M.Adj x y) (xC : x ∈ C) (yC : y ∈ C) : False := by
        have ly : y ∈ L := bip.symm.mem_of_mem_adj r (M.adj_sub e)
        have h := closed _ _ (.single (.inr ⟨r, e⟩)) (by simp [Set.mem_symmDiff, r, xC])
        simp [Set.mem_symmDiff, ly, yC] at h
      rcases bip.mem_of_adj (M.adj_sub e) with ⟨_, r⟩ | ⟨r, _⟩
      · exact no r e.symm yc xc
      · exact no r e xc yc

/-- **Forced-in region of the alternating graph.** Vertices reachable from an exposed left
vertex must belong to every admissible set. Reachability includes paths of length zero.

Source: Bérczi, Iwata, Kato and Yamaguchi, [§2.2, p. 5, description of $V_0$](https://arxiv.org/pdf/1612.08828v2#page=6),
for the Dulmage–Mendelsohn decomposition. -/
@[expose] public def forcedIn (L : Set V) (M : G.Subgraph) : Set V :=
  {v | ∃ x ∈ L, x ∉ M.verts ∧ ReflTransGen (arc L M) x v}

/-- **Forced-out region of the alternating graph.** Vertices that can reach an exposed
right vertex are excluded from every admissible set. The direction of this reachability
is opposite to the search from the exposed left vertices.

Source: Bérczi et al., [§2.2, p. 5, description of $V_\infty$](https://arxiv.org/pdf/1612.08828v2#page=6). -/
@[expose] public def forcedOut (L : Set V) (M : G.Subgraph) : Set V :=
  {v | ∃ y ∉ L, y ∉ M.verts ∧ ReflTransGen (arc L M) v y}

private lemma raised {L : Set V} {x y : V} (p : reach L M x y) (h : x ∈ forcedIn L M) :
    y ∈ forcedIn L M := by
  obtain ⟨a, l, free, r⟩ := h; exact ⟨a, l, free, r.trans p⟩
private lemma lowered {L : Set V} {x y : V} (p : reach L M x y) (h : y ∈ forcedOut L M) :
    x ∈ forcedOut L M := by
  obtain ⟨a, l, free, r⟩ := h; exact ⟨a, l, free, p.trans r⟩

private lemma interval {L U : Set V} : Admissible L M U ↔ forcedIn L M ⊆ U ∧ U ⊆ (forcedOut L M)ᶜ ∧
    ∀ x y, reach L M x y → x ∈ U → y ∈ U := by
  constructor
  · rintro ⟨l, r, cl⟩; refine ⟨?_, ?_, cl⟩
    · rintro _ ⟨x, left, free, p⟩; exact cl _ _ p (l x left free)
    · rintro x hx ⟨y, right, free, p⟩; exact r y right free (cl _ _ p hx)
  · rintro ⟨lo, hi, cl⟩; exact ⟨fun v l f => lo ⟨v, l, f, .refl⟩,
      fun v r f inU => hi inU ⟨v, r, f, .refl⟩, cl⟩

private lemma disj [Finite V] {L : Set V} (bip : G.IsBipartiteWith L Lᶜ)
    (hm : IsMaximumMatching G M) :
    Disjoint (forcedIn L M) (forcedOut L M) := by
  obtain ⟨C, sz, h⟩ := G.vertexCoverNum_exists
  obtain ⟨lo, hi, _⟩ := interval.mp ((minimum_iff_admissible bip hm C).mp ⟨h, sz⟩)
  exact Set.disjoint_left.mpr fun _ l r => hi (lo l) r

private lemma min_adm {L : Set V} (d : Disjoint (forcedIn L M) (forcedOut L M)) :
    Admissible L M (forcedIn L M) :=
  interval.mpr ⟨Set.Subset.rfl, fun _ a b => Set.disjoint_left.mp d a b, fun _ _ => raised⟩
private lemma max_adm {L : Set V} (d : Disjoint (forcedIn L M) (forcedOut L M)) :
    Admissible L M (forcedOut L M)ᶜ :=
  interval.mpr ⟨fun _ a b => Set.disjoint_left.mp d a b, Set.Subset.rfl,
      fun _ _ p h b => h (lowered p b)⟩

private lemma completion {L P N : Set V} (d : Disjoint (forcedIn L M) (forcedOut L M)) :
    (∃ U, Admissible L M U ∧ P ⊆ U ∧ Disjoint U N) ↔
    Disjoint P (forcedOut L M) ∧ Disjoint (forcedIn L M) N ∧
      (∀ x ∈ P, ∀ y ∈ N, ¬ reach L M x y) := by
  constructor
  · rintro ⟨U, h, inc, exc⟩; obtain ⟨lo, hi, cl⟩ := interval.mp h
    exact ⟨Set.disjoint_left.mpr (fun _ hx => hi (inc hx)), exc.mono_left lo,
      fun x hx y hy p => Set.disjoint_left.mp exc (cl x y p (inc hx)) hy⟩
  · rintro ⟨safe, ok, no⟩; let U : Set V := forcedIn L M ∪ {y | ∃ x ∈ P, reach L M x y}
    refine ⟨U, interval.mpr ⟨Set.subset_union_left, ?_, ?_⟩, fun x hx => .inr ⟨x, hx, .refl⟩, ?_⟩
    · rintro y (h | ⟨x, hx, p⟩) out
      · exact Set.disjoint_left.mp d h out
      · exact Set.disjoint_left.mp safe hx (lowered p out)
    · rintro x y path (h | ⟨a, ha, p⟩)
      · exact .inl (raised path h)
      · exact .inr ⟨a, ha, p.trans path⟩
    · apply Set.disjoint_left.mpr; rintro y (h | ⟨x, hx, p⟩) neg
      · exact Set.disjoint_left.mp ok h neg
      · exact no x hx y neg p

/-- **Simultaneous constraints on a minimum cover.** For a finite bipartite graph with the
indicated left side and a maximum matching, in left-reversed coordinates, sets
$P, N$ of required and forbidden vertices extend to one minimum cover exactly when no
required vertex is forced out, no forbidden vertex is forced in, and no required vertex
can reach a forbidden vertex. In particular, exclusions are checked simultaneously, not
just by showing that individual choices are possible. To impose memberships on the cover
itself, write $R,F$ for the required and forbidden cover vertices. Test
$P=(R\setminus L)\cup(F\cap L)$ and $N=(F\setminus L)\cup(R\cap L)$: membership
is reversed on the left and unchanged on the right.

Source: Kita, [§2, Theorem 2.9, p. 4](https://arxiv.org/pdf/1606.08246v1#page=4),
for the ideal description. This is the resulting constrained-extension criterion. -/
public theorem constrained_minimum_iff [Finite V] {L : Set V} (bip : G.IsBipartiteWith L Lᶜ)
    (hm : IsMaximumMatching G M) (P N : Set V) :
    (∃ C, G.IsVertexCover C ∧ C.encard = G.vertexCoverNum ∧ P ⊆ L ∆ C ∧ Disjoint (L ∆ C) N) ↔
    Disjoint P (forcedOut L M) ∧ Disjoint (forcedIn L M) N ∧
      ∀ x ∈ P, ∀ y ∈ N, ¬ ReflTransGen (arc L M) x y := by
  rw [← completion (disj bip hm)]; constructor
  · rintro ⟨C, h, sz, inc, exc⟩; exact ⟨_, (minimum_iff_admissible bip hm C).mp ⟨h, sz⟩, inc, exc⟩
  · rintro ⟨U, adm, inc, exc⟩
    obtain ⟨h, sz⟩ := (minimum_iff_admissible bip hm (L ∆ U)).mpr
      (by rwa [symmDiff_symmDiff_cancel_left])
    exact ⟨_, h, sz, by rwa [symmDiff_symmDiff_cancel_left], by rwa [symmDiff_symmDiff_cancel_left]⟩

/-- **Extremal minimum covers.** For a finite bipartite graph with the indicated left side
and a maximum matching, undo the left-side reversal on the forced-in set and on
the complement of the forced-out set. These are both minimum covers. Every minimum
cover lies between them in reversed coordinates, so each vertex outside the two forced
regions takes both possible values among minimum covers.

Sources:
- Dulmage and Mendelsohn, *Coverings of Bipartite Graphs* (1958),
  [Theorem 7, p. 522](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00045569#page=6),
  give the two extreme minimum covers under the side order.
- Bérczi et al., [§2.2, p. 5](https://arxiv.org/pdf/1612.08828v2#page=6), and Kita,
  [§2, Theorem 2.9, p. 4](https://arxiv.org/pdf/1606.08246v1#page=4). -/
public theorem extremal_minimum_covers [Finite V] {L : Set V} (bip : G.IsBipartiteWith L Lᶜ)
    (hm : IsMaximumMatching G M) :
    let A := forcedIn L M; let B := (forcedOut L M)ᶜ
    (G.IsVertexCover (L ∆ A) ∧ (L ∆ A).encard = G.vertexCoverNum) ∧
    (G.IsVertexCover (L ∆ B) ∧ (L ∆ B).encard = G.vertexCoverNum) ∧
    ∀ C : Set V, G.IsVertexCover C → C.encard = G.vertexCoverNum → A ⊆ L ∆ C ∧ L ∆ C ⊆ B := by
  refine ⟨(minimum_iff_admissible bip hm _).mpr ?_, (minimum_iff_admissible bip hm _).mpr ?_, ?_⟩
  · rw [symmDiff_symmDiff_cancel_left]; exact min_adm (disj bip hm)
  · rw [symmDiff_symmDiff_cancel_left]; exact max_adm (disj bip hm)
  · intro C h sz; have key := interval.mp ((minimum_iff_admissible bip hm _).mp ⟨h, sz⟩)
    exact ⟨key.1, key.2.1⟩

/-- **Universal implications among minimum covers.** For a finite bipartite graph with the
indicated left side and a maximum matching, in left-reversed coordinates,
$x$ implies $y$ for every optimal cover exactly when $x$ is forced out, $y$ is forced in,
or $y$ is reachable from $x$. On flexible vertices reachability is therefore intrinsic
to the family of minimum covers, not to the choice of the witnessing maximum matching.

Source: Bérczi et al., [§2.2, p. 5, order on the DM partition](https://arxiv.org/pdf/1612.08828v2#page=6),
and Kita, [Theorem 2.9, p. 4](https://arxiv.org/pdf/1606.08246v1#page=4). -/
public theorem implication_iff [Finite V] {L : Set V} (bip : G.IsBipartiteWith L Lᶜ)
    (hm : IsMaximumMatching G M) (x y : V) :
    (∀ C, G.IsVertexCover C → C.encard = G.vertexCoverNum → x ∈ L ∆ C → y ∈ L ∆ C) ↔
      x ∈ forcedOut L M ∨ y ∈ forcedIn L M ∨ ReflTransGen (arc L M) x y := by
  classical
  have h := constrained_minimum_iff bip hm ({x} : Set V) {y}
  simp only [Set.singleton_subset_iff, Set.disjoint_singleton_right, Set.disjoint_singleton_left,
    Set.mem_singleton_iff, forall_eq] at h
  constructor
  · intro impl; by_contra! no
    obtain ⟨C, c, sz, cx, cy⟩ := h.mpr no; exact cy (impl C c sz cx)
  · intro yes C c sz cx; by_contra cy
    have no := h.mp ⟨C, c, sz, cx, cy⟩; tauto

/-- **Flexible vertices of the alternating cover decomposition.** These vertices belong to neither
forced region. For a maximum matching of a finite bipartite graph with bipartition $L$, $L^c$ each
can be selected or omitted, but choices at different vertices need not be independent.

Source: Bérczi et al., [§2.2, p. 5, the set $V_*$](https://arxiv.org/pdf/1612.08828v2#page=6). -/
@[expose] public def Flexible (L : Set V) (M : G.Subgraph) :=
  {v : V // v ∉ forcedIn L M ∧ v ∉ forcedOut L M}

/-- **Reachability order before contracting flexible components.** One flexible vertex is
below another when some forward alternating walk leads from the former to the latter.

Source: Bérczi et al., [§2.2, p. 5](https://arxiv.org/pdf/1612.08828v2#page=6). -/
public instance instFlexiblePreorder (L : Set V) (M : G.Subgraph) : Preorder (Flexible L M) where
  le x y := ReflTransGen (arc L M) x.val y.val
  le_refl _ := .refl
  le_trans _ _ _ := ReflTransGen.trans

/-- **Partially ordered flexible blocks.** Identify flexible vertices that reach each
other using alternating implications. One block precedes another precisely when the
first can reach the second, so all vertices of a block must make the same reversed choice.

Source: Bérczi et al., [§2.2, p. 5, strongly connected components of the flexible region](https://arxiv.org/pdf/1612.08828v2#page=6).
The order here follows arcs rather than reversing them. -/
public abbrev Block (L : Set V) (M : G.Subgraph) := Antisymmetrization (Flexible L M) (· ≤ ·)

private abbrev blk {L : Set V} (x : Flexible L M) : Block L M := toAntisymmetrization _ x
private noncomputable abbrev reprV {L : Set V} (b : Block L M) : Flexible L M :=
  ofAntisymmetrization _ b

/-- **Minimum vertex covers with a choice of left side.** An element is an actual cover
whose cardinality equals the graph's vertex-cover number. The left side specifies the
order, not an extra constraint on the cover.

Source: Kita, [§2, Theorems 2.2–2.3 and 2.9, pp. 3–4](https://arxiv.org/pdf/1606.08246v1#page=4). -/
@[expose] public def Cover (G : SimpleGraph V) (_L : Set V) :=
  {C : Set V // G.IsVertexCover C ∧ C.encard = G.vertexCoverNum}

/-- **Side order on minimum covers.** Compare covers by inclusion on the left side and
reverse inclusion on the right. This is not ordinary inclusion of the full vertex sets.

Sources:
- Dulmage and Mendelsohn, *Coverings of Bipartite Graphs* (1958),
  [Theorem 6 and its corollary, p. 522](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00045569#page=6):
  inclusion of left parts reverses inclusion of right parts, and the left part determines the
  cover.
- Kita, [§2, Theorem 2.9, p. 4](https://arxiv.org/pdf/1606.08246v1#page=4), for the opposite
  choices on the two sides. -/
public instance instCoverOrder (G : SimpleGraph V) (L : Set V) : PartialOrder (Cover G L) :=
  PartialOrder.lift (fun c : Cover G L => (L ∆ c.val)ᶜ) (by
    intro c d h; apply Subtype.ext; have eq : L ∆ c.val = L ∆ d.val := compl_injective h
    rw [← symmDiff_symmDiff_cancel_left L c.val, ← symmDiff_symmDiff_cancel_left L d.val, eq])

private def lowerOf {L U : Set V} (h : Admissible L M U) : LowerSet (Block L M) where
  carrier := {b | (reprV b).val ∉ U}
  lower' := by
    intro b a le no yes
    have p : reach L M (reprV a).val (reprV b).val :=
      ofAntisymmetrization_le_ofAntisymmetrization_iff.mpr le
    exact no (h.2.2 _ _ p yes)

private lemma mem_lower {L U : Set V} (h : Admissible L M U) (x : Flexible L M) :
    blk x ∈ lowerOf h ↔ x.val ∉ U := by
  have eq : blk (reprV (blk x)) = blk x := toAntisymmetrization_ofAntisymmetrization _ _
  obtain ⟨a, b⟩ := (toAntisymmetrization_eq _ _ _).mp eq
  exact not_congr ⟨h.2.2 _ _ a, h.2.2 _ _ b⟩

private def decode {L : Set V} (K : LowerSet (Block L M)) : Set V :=
  forcedIn L M ∪ {v | ∃ h : v ∉ forcedIn L M ∧ v ∉ forcedOut L M, blk (⟨v, h⟩ : Flexible L M) ∉ K}

private lemma dec_free {L : Set V} (K : LowerSet (Block L M)) (x : Flexible L M) :
    x.val ∈ decode K ↔ blk x ∉ K := by
  cases x with | mk v h => simp [decode, h.1, h.2]

private lemma dec_adm {L : Set V} (d : Disjoint (forcedIn L M) (forcedOut L M))
    (K : LowerSet (Block L M)) :
    Admissible L M (decode K) := by
  refine interval.mpr ⟨Set.subset_union_left, ?_, ?_⟩
  · rintro _ (inside | ⟨flex, _⟩); exacts [Set.disjoint_left.mp d inside, flex.2]
  · rintro x y p (inside | ⟨fx, no⟩)
    · exact .inl (raised p inside)
    · by_cases yes : y ∈ forcedIn L M
      · exact .inl yes
      have fy : y ∉ forcedIn L M ∧ y ∉ forcedOut L M := ⟨yes, fun out => fx.2 (lowered p out)⟩
      have le : blk (⟨x, fx⟩ : Flexible L M) ≤ blk (⟨y, fy⟩ : Flexible L M) := p
      exact .inr ⟨fy, fun hy => no (K.lower le hy)⟩

private lemma dec_enc {L U : Set V} (h : Admissible L M U) : decode (lowerOf h) = U := by
  classical
  ext v; obtain ⟨lo, hi, _⟩ := interval.mp h
  by_cases pos : v ∈ forcedIn L M
  · exact iff_of_true (.inl pos) (lo pos)
  by_cases neg : v ∈ forcedOut L M
  · refine iff_of_false ?_ (fun yes => hi yes neg)
    rintro (inside | ⟨flex, _⟩); exacts [pos inside, flex.2 neg]
  let x : Flexible L M := ⟨v, pos, neg⟩
  exact (dec_free (lowerOf h) x).trans ((not_congr (mem_lower h x)).trans not_not)

private lemma enc_dec {L : Set V} (d : Disjoint (forcedIn L M) (forcedOut L M))
    (K : LowerSet (Block L M)) :
    lowerOf (dec_adm d K) = K := by
  classical
  apply SetLike.ext; intro b
  have eq : blk (reprV b) = b := toAntisymmetrization_ofAntisymmetrization _ _
  conv_lhs => rw [← eq, mem_lower, dec_free, not_not, eq]

/-- **Dulmage–Mendelsohn ideal representation of minimum covers.** On a finite bipartite
graph with a maximum matching, the ordered family of minimum covers is order-isomorphic
to the lower sets of the flexible block poset. A lower set records which flexible blocks
are excluded in left-reversed coordinates. Forced regions supply no independent choices.
Consequently this is a distributive lattice, including for unbalanced graphs and isolates.

Sources:
- Dulmage and Mendelsohn, *Coverings of Bipartite Graphs* (1958),
  [Theorems 10–11, pp. 525–528](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00045569#page=9),
  describe minimum covers by complementary choices of blocks: a choice covers the whole graph
  exactly when it leaves no cross-block edge uncovered.
- Dulmage and Mendelsohn's classical theorem as presented in Kita,
  [Theorem 2.9, p. 4](https://arxiv.org/pdf/1606.08246v1#page=4), and the maximum-matching
  computation of the blocks in Bérczi et al.,
  [§2.2, p. 5](https://arxiv.org/pdf/1612.08828v2#page=6). -/
public noncomputable def idealEquiv [Finite V] {L : Set V} (bip : G.IsBipartiteWith L Lᶜ)
    (hm : IsMaximumMatching G M) : Cover G L ≃o LowerSet (Block L M) := by
  classical
  let enc (c : Cover G L) := lowerOf ((minimum_iff_admissible bip hm _).mp c.prop)
  let d := disj bip hm
  let dec (K : LowerSet (Block L M)) : Cover G L := ⟨L ∆ decode K,
    (minimum_iff_admissible bip hm _).mpr
      (by rw [symmDiff_symmDiff_cancel_left]; exact dec_adm d K)⟩
  have eq (c : Cover G L) : decode (enc c) = L ∆ c.val := dec_enc _
  refine { toFun := enc, invFun := dec, left_inv := ?_, right_inv := ?_, map_rel_iff' := ?_ }
  · intro c; apply Subtype.ext; change L ∆ decode (enc c) = _
    rw [eq, symmDiff_symmDiff_cancel_left]
  · intro K; change lowerOf _ = K
    have rev : L ∆ (dec K).val = decode K := symmDiff_symmDiff_cancel_left ..
    have move {U W : Set V} (a : Admissible L M U) (b : Admissible L M W) (e : U = W) :
        lowerOf a = lowerOf b := by subst W; rfl
    exact (move _ (dec_adm d K) rev).trans (enc_dec d K)
  · intro c e; change (enc c : Set (Block L M)) ⊆ enc e ↔ (L ∆ c.val)ᶜ ⊆ (L ∆ e.val)ᶜ
    constructor
    · intro sub v vc ve; rw [← eq c] at vc; rw [← eq e] at ve
      rcases ve with inside | ⟨fv, h⟩
      · exact vc (.inl inside)
      · exact vc (.inr ⟨fv, fun hc => h (sub hc)⟩)
    · intro sub b hb
      change (reprV b).val ∉ L ∆ c.val at hb; exact sub hb

private abbrev minimum (C : Set V) := G.IsVertexCover C ∧ C.encard = G.vertexCoverNum

private lemma admissible_for_both [Finite V] {L : Set V} (bip : G.IsBipartiteWith L Lᶜ)
    (hm : IsMaximumMatching G M) {N : G.Subgraph} (hn : IsMaximumMatching G N) (U : Set V) :
    Admissible L M U ↔ Admissible L N U := by
  have h := ((minimum_iff_admissible bip hm (L ∆ U)).symm).trans
    (minimum_iff_admissible bip hn _)
  rwa [symmDiff_symmDiff_cancel_left] at h

/-- **The cover blocks are canonical across maximum matchings.** For a finite bipartite
graph with the indicated left side, replacing a maximum matching by any other leaves both forced
regions unchanged. Between vertices outside those regions the entire directed reachability relation
is unchanged. In particular the flexible strongly connected components and their partial order are
intrinsic.

Source: Dulmage–Mendelsohn decomposition in Bérczi et al., [§2.2, p. 5](https://arxiv.org/pdf/1612.08828v2#page=6),
for the canonical partition and its computation from an arbitrary maximum matching. -/
public theorem independent_of_maximum_matching [Finite V] {L : Set V} (bip : G.IsBipartiteWith L Lᶜ)
    {N : G.Subgraph} (hm : IsMaximumMatching G M) (hn : IsMaximumMatching G N) :
    forcedIn L M = forcedIn L N ∧ forcedOut L M = forcedOut L N ∧
    ∀ x y : Flexible L M, ReflTransGen (arc L M) x.val y.val ↔
      ReflTransGen (arc L N) x.val y.val := by
  have iffU := admissible_for_both bip hm hn
  have inEq := Set.Subset.antisymm
    (interval.mp ((iffU _).mpr (min_adm (disj bip hn)))).1
    (interval.mp ((iffU _).mp (min_adm (disj bip hm)))).1
  have outEq : forcedOut L M = forcedOut L N := compl_injective (Set.Subset.antisymm
    (interval.mp ((iffU _).mp (max_adm (disj bip hm)))).2.1
    (interval.mp ((iffU _).mpr (max_adm (disj bip hn)))).2.1)
  refine ⟨inEq, outEq, fun x y => ?_⟩
  have iffR := (implication_iff bip hm x.val y.val).symm.trans (implication_iff bip hn _ _)
  simpa only [← inEq, ← outEq, x.prop.2, y.prop.1, false_or] using iffR

/-- **Meet and join of minimum covers in side coordinates.** Given two minimum covers of a finite
bipartite graph with the indicated left side,
intersecting their left parts and uniting their right parts gives another minimum cover;
uniting their left parts and intersecting their right parts does too. In left-reversed
coordinates these operations are union and intersection, respectively.

Sources:
- Dulmage and Mendelsohn, *Coverings of Bipartite Graphs* (1958),
  [Theorem 5, p. 521](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00045569#page=5),
  prove exactly these two operations on minimum exterior pairs.
- Kita, [§2, Theorem 2.9, p. 4](https://arxiv.org/pdf/1606.08246v1#page=4), for the ideal
  description of minimum covers of bipartite graphs. -/
public theorem minimum_side_operations [Finite V] {L : Set V} (bip : G.IsBipartiteWith L Lᶜ)
    (C K : Cover G L) :
    let A := (L ∩ (C.val ∩ K.val)) ∪ (Lᶜ ∩ (C.val ∪ K.val))
    let B := (L ∩ (C.val ∪ K.val)) ∪ (Lᶜ ∩ (C.val ∩ K.val))
    (G.IsVertexCover A ∧ A.encard = G.vertexCoverNum) ∧
      G.IsVertexCover B ∧ B.encard = G.vertexCoverNum := by
  classical
  intro A B
  obtain ⟨M, hm⟩ := exists_maximum_matching G
  have ⟨a, b, c⟩ := (minimum_iff_admissible bip hm _).mp C.prop
  have ⟨u, v, w⟩ := (minimum_iff_admissible bip hm _).mp K.prop
  have eqA : L ∆ A = L ∆ C.val ∪ L ∆ K.val := by
    ext i; by_cases h : i ∈ L <;> simp [Set.mem_symmDiff, A, h]; tauto
  have eqB : L ∆ B = L ∆ C.val ∩ L ∆ K.val := by
    ext i; by_cases h : i ∈ L <;> simp [Set.mem_symmDiff, B, h]
  rw [minimum_iff_admissible bip hm B, minimum_iff_admissible bip hm A, eqA, eqB]
  exact ⟨⟨fun i l f => .inl (a i l f), fun i r f h => h.elim (b i r f) (v i r f),
    fun _ _ p h => h.imp (c _ _ p) (w _ _ p)⟩, ⟨fun i l f => ⟨a i l f, u i l f⟩,
    fun i r f h => b i r f h.1, fun _ _ p h => ⟨c _ _ p h.1, w _ _ p h.2⟩⟩⟩

/-- **Uniqueness criterion for the minimum cover.** For a finite bipartite graph with the
indicated left side and a maximum matching, there is exactly one minimum vertex
cover if and only if every vertex is forced in or forced out in the reversed coordinates.
This differs from uniqueness of a maximum matching; it includes the graph with no edges.

Source: Bérczi et al., [§2.2, p. 5](https://arxiv.org/pdf/1612.08828v2#page=6) and
Kita, [Theorem 2.9, p. 4](https://arxiv.org/pdf/1606.08246v1#page=4), via the extremal covers. -/
public theorem unique_minimum_iff [Finite V] {L : Set V} (bip : G.IsBipartiteWith L Lᶜ)
    (hm : IsMaximumMatching G M) :
    (∃! C : Set V, G.IsVertexCover C ∧ C.encard = G.vertexCoverNum) ↔
      forcedIn L M ∪ forcedOut L M = Set.univ := by
  classical
  obtain ⟨low, high, bounds⟩ := extremal_minimum_covers bip hm
  constructor
  · intro unique; have eq := unique.unique low high
    have e := congrArg (L ∆ ·) eq; simp only [symmDiff_symmDiff_cancel_left] at e
    apply Set.eq_univ_of_forall; intro x; by_cases out : x ∈ forcedOut L M
    · exact .inr out
    · exact .inl (e.symm ▸ out)
  · intro all; refine ⟨_, low, ?_⟩; rintro C ⟨cov, sz⟩; rw [← symmDiff_symmDiff_cancel_left L C]
    congr 1; apply Set.Subset.antisymm _ (bounds C cov sz).1; intro x hx
    have mem : x ∈ forcedIn L M ∪ forcedOut L M := all ▸ Set.mem_univ x
    exact mem.resolve_right ((bounds C cov sz).2 hx)

/-- **The bipartite order graph of a poset.** Use left and right copies of each element and an edge
from left $i$ to right $j$ precisely when $i\le j$. For finite $P$, minimum covers choose exactly
one copy per label, and choosing left copies by a lower set and right copies by its complement is an
order isomorphism from the ideal lattice onto this graph's minimum covers.

Sources:
- Herzog, Hibi and Ohsugi,
  [*Unmixed bipartite graphs and sublattices of the Boolean lattices*](https://doi.org/10.1007/s10801-009-0168-1),
  [§2, Lemma 2.1, pp. 3–4](https://arxiv.org/pdf/0806.1088v1#page=3), construct the graph with
  edge $x_i y_j$ exactly when $i\le j$. Herzog and Hibi,
  [§3, Lemma 3.1, p. 9](https://arxiv.org/pdf/math/0307235v1#page=9), give the edge-ideal
  antecedent.
- For the general bipartite construction and classification, see Bérczi et al.,
  [§2.3, p. 5](https://arxiv.org/pdf/1612.08828v2#page=6), and Kita,
  [Theorem 2.9, p. 4](https://arxiv.org/pdf/1606.08246v1#page=4). -/
public def orderGraph (P : Type*) [PartialOrder P] : SimpleGraph (P ⊕ P) where
  Adj p q := match p, q with
    | .inl i, .inr j | .inr j, .inl i => i ≤ j
    | _, _ => False
  symm := ⟨by rintro (i | i) (j | j) <;> exact id⟩
  loopless := ⟨by rintro (i | i) <;> exact id⟩

private def onLeft (P : Type*) := Set.range (@Sum.inl P P)
private def posetM (P : Type*) [PartialOrder P] : (orderGraph P).Subgraph where
  verts := Set.univ
  Adj p q := match p, q with
    | .inl i, .inr j | .inr j, .inl i => i = j
    | _, _ => False
  adj_sub := by rintro (i|i) (j|j) h <;> first | exact h.elim | exact le_of_eq h
  edge_vert := by simp
  symm := ⟨by rintro (i|i) (j|j) <;> exact id⟩

private lemma posetBip (P : Type*) [PartialOrder P] :
    (orderGraph P).IsBipartiteWith (onLeft P) (onLeft P)ᶜ where
  disjoint := disjoint_compl_right
  mem_of_adj := by rintro (i|i) (j|j) h <;> simp_all [onLeft, orderGraph]

private lemma posetMatch (P : Type*) [PartialOrder P] [Finite P] :
    IsMaximumMatching (orderGraph P) (posetM P) := by
  have match' : (posetM P).IsMatching := by
    intro v _; cases v with
    | inl i => exact ⟨.inr i, rfl, by rintro (a|a) h; exacts [h.elim, congrArg Sum.inr (Eq.symm h)]⟩
    | inr i => exact ⟨.inl i, rfl, by rintro (a|a) h; exacts [congrArg Sum.inl h, h.elim]⟩
  have cov : (orderGraph P).IsVertexCover (onLeft P) := by
    rintro (i|i) (j|j) h <;> simp_all [orderGraph, onLeft]
  have eq := (tight_iff match' cov).mpr ⟨fun _ _ => Set.mem_univ _, by
    rintro (a|a) (b|b) h ha hb <;> simp_all [posetM, onLeft]⟩
  exact ⟨match', fun _ hn => (weak hn cov).trans eq.ge⟩

/-- **Explicit ideal-to-cover isomorphism for the order graph.** For a finite poset, a lower set $I$
selects left $i$ for $i\in I$ and right $i$ for $i\notin I$. This bijection preserves the order by
increasing left choice and decreasing right choice, including for the empty poset.

Sources:
- Herzog, Hibi and Ohsugi,
  [*Unmixed bipartite graphs and sublattices of the Boolean lattices*](https://doi.org/10.1007/s10801-009-0168-1),
  [§2, Lemma 2.1, pp. 3–4](https://arxiv.org/pdf/0806.1088v1#page=3), identify a poset ideal
  with its left copies and the right copies of its complement. Their covers are
  inclusion-minimal; each contains one vertex per diagonal matching edge, so these are exactly
  the minimum covers. Herzog and Hibi,
  [§3, Lemma 3.1, p. 9](https://arxiv.org/pdf/math/0307235v1#page=9), give the edge-ideal
  antecedent.
- For the general bipartite construction and classification, see Bérczi et al.,
  [§2.3, p. 5](https://arxiv.org/pdf/1612.08828v2#page=6), and Kita,
  [Theorem 2.9, p. 4](https://arxiv.org/pdf/1606.08246v1#page=4). -/
public noncomputable def orderGraphEquiv (P : Type*) [PartialOrder P] [Finite P] :
    LowerSet P ≃o Cover (orderGraph P) (Set.range (@Sum.inl P P)) := by
  classical
  let make (I : LowerSet P) : Set (P ⊕ P) := {p | p.elim (· ∈ I) (· ∉ I)}
  have opt (I : LowerSet P) : minimum (G := orderGraph P) (make I) := by
    have cov : (orderGraph P).IsVertexCover (make I) := by
      have pick {i j : P} (le : i ≤ j) : i ∈ I ∨ j ∉ I :=
        or_iff_not_imp_right.mpr fun mem => I.lower le (not_not.mp mem)
      rintro (i|i) (j|j) h <;> first | exact h.elim | exact pick h | exact (pick h).symm
    have eq := (tight_iff (posetMatch P).1 cov).mpr ⟨fun _ _ => Set.mem_univ _, by
      rintro (a|a) (b|b) h; all_goals first | exact h.elim | change a = b at h | change b = a at h
      all_goals subst b; simp [make]⟩
    exact ⟨cov, by rw [← max_min (posetBip P) (posetMatch P), eq, Set.coe_ncard_eq_encard]⟩
  let f (I : LowerSet P) : Cover (orderGraph P) (onLeft P) := ⟨make I, opt I⟩
  have incl (I J : LowerSet P) : f I ≤ f J ↔ I ≤ J := by
    change (_ ∆ make I)ᶜ ⊆ (_ ∆ make J)ᶜ ↔ _
    constructor
    · intro sub i hi; have h := @sub (.inl i)
      simpa [Set.mem_symmDiff, make, onLeft] using
        h (by simpa [Set.mem_symmDiff, make, onLeft] using hi)
    · intro sub p; cases p with
      | inl i => simpa [Set.mem_symmDiff, make, onLeft] using @sub i
      | inr i => simpa [Set.mem_symmDiff, make, onLeft] using @sub i
  have bij : Function.Bijective f := by
    constructor
    · intro I J eq; exact le_antisymm ((incl I J).mp eq.le) ((incl J I).mp eq.ge)
    · intro C; obtain ⟨cov, sz⟩ := C.prop
      have count : (posetM P).edgeSet.ncard = C.val.ncard := by
        have e := (max_min (posetBip P) (posetMatch P)).trans sz.symm
        rw [← Set.coe_ncard_eq_encard C.val, Nat.cast_inj] at e; exact e
      have pair (i : P) : Sum.inr i ∈ C.val ↔ Sum.inl i ∉ C.val := by
        have a : (posetM P).Adj (.inl i) (.inr i) := rfl
        exact ⟨fun hr hl => ((tight_iff (posetMatch P).1 cov).mp count).2 _ _ a hl hr,
          fun nl => (cov ((posetM P).adj_sub a)).resolve_left nl⟩
      let I : LowerSet P := {
        carrier := {i | Sum.inl i ∈ C.val}
        lower' := by
          intro j i le hj; change Sum.inl i ∈ C.val
          exact (cov (show (orderGraph P).Adj (.inl i) (.inr j) from le)).resolve_right
            (fun h => (pair j).mp h hj) }
      refine ⟨I, Subtype.ext ?_⟩; ext p; cases p with
      | inl i => rfl
      | inr i => exact (pair i).symm
  exact { toEquiv := Equiv.ofBijective f bij, map_rel_iff' := incl _ _ }

private abbrev neighbors (G : SimpleGraph V) (A : Set V) := ⋃ a ∈ A, G.neighborSet a
private def fromLeft (G : SimpleGraph V) (L A : Set V) := (L \ A) ∪ neighbors G A

private lemma fromLeft_cover {L A : Set V} (bip : G.IsBipartiteWith L Lᶜ) :
    G.IsVertexCover (fromLeft G L A) := by
  classical
  have side {i j : V} (hi : i ∈ L) (edge : G.Adj i j) :
      i ∈ fromLeft G L A ∨ j ∈ fromLeft G L A := by
    by_cases a : i ∈ A
    · exact .inr (.inr (Set.mem_iUnion₂.mpr ⟨i, a, edge⟩))
    · exact .inl (.inl ⟨hi, a⟩)
  intro i j e; rcases bip.mem_of_adj e with ⟨l, _⟩ | ⟨_, l⟩
  · exact side l e
  · exact (side l e.symm).symm

private lemma contained (L : Set V) {C : Set V} (cov : G.IsVertexCover C) :
    fromLeft G L (L \ C) ⊆ C := by
  classical
  rintro x (⟨h, neg⟩ | n)
  · by_contra no; exact neg ⟨h, no⟩
  · obtain ⟨a, ha, edge⟩ := Set.mem_iUnion₂.mp n; exact (cov edge).resolve_left ha.2

private lemma min_iff [Finite V] (C : Set V) (cov : G.IsVertexCover C) :
    C.encard = G.vertexCoverNum ↔ ∀ K, G.IsVertexCover K → C.ncard ≤ K.ncard := by
  constructor
  · intro eq K hk; have h := hk.vertexCoverNum_le
    rw [← eq, ← Set.coe_ncard_eq_encard C, ← Set.coe_ncard_eq_encard K] at h
    exact_mod_cast h
  · intro all; obtain ⟨K, sz, hk⟩ := G.vertexCoverNum_exists
    rw [← sz, ← Set.coe_ncard_eq_encard C, ← Set.coe_ncard_eq_encard K]
    have h := cov.vertexCoverNum_le
    rw [← sz, ← Set.coe_ncard_eq_encard K, ← Set.coe_ncard_eq_encard C] at h
    exact_mod_cast (all K hk).antisymm (by exact_mod_cast h)

private lemma canon_card [Finite V] {L A : Set V} (bip : G.IsBipartiteWith L Lᶜ) (sub : A ⊆ L) :
    ((fromLeft G L A).ncard : ℤ) = L.ncard - ((A.ncard : ℤ) - (neighbors G A).ncard) := by
  have dis : Disjoint (L \ A) (neighbors G A) := by
    apply Set.disjoint_left.mpr; rintro x hx hn; obtain ⟨a, ha, e⟩ := Set.mem_iUnion₂.mp hn
    exact (bip.mem_of_mem_adj (sub ha) e : x ∉ L) hx.1
  rw [fromLeft, Set.ncard_union_eq dis]; have h := Set.ncard_sdiff_add_ncard_of_subset sub; omega

/-- **All maximizing Hall witnesses are exactly the omitted left sides of minimum covers.**
For a finite bipartite graph and a subset $A$ of the left side $L$, let $N(A)$ be its right
neighbors. All minimum covers are obtained as $(L\setminus A)\cup N(A)$, precisely for the sets $A$
maximizing $|A|-|N(A)|$. The subtraction is signed. In particular every minimum cover is determined
by its left part, even when vertices are exposed or isolated.

Sources:
- Dulmage and Mendelsohn, *Coverings of Bipartite Graphs* (1958),
  [p. 517](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00045569#page=1),
  explicitly identify Ore’s finite maximum-deficiency sets with complements of the left parts of
  minimum exterior pairs.
- Dulmage–Mendelsohn minimizer-lattice construction in Bérczi et al.,
  [§2.2, equation (2), pp. 4–5](https://arxiv.org/pdf/1612.08828v2#page=5), using the negative
  of their objective. -/
public theorem hall_witness_iff [Finite V] {L : Set V} (bip : G.IsBipartiteWith L Lᶜ) (C : Set V) :
    let N (A : Set V) := ⋃ a ∈ A, G.neighborSet a
    let A := L \ C
    (G.IsVertexCover C ∧ C.encard = G.vertexCoverNum) ↔
      C = (L \ A) ∪ N A ∧ ∀ B ⊆ L, (B.ncard : ℤ) - (N B).ncard ≤ (A.ncard : ℤ) - (N A).ncard := by
  intro N A
  have sub : A ⊆ L := Set.sdiff_subset
  have ca := canon_card bip sub
  change minimum C ↔ C = fromLeft G L A ∧ _
  constructor
  · rintro ⟨cov, eq⟩
    have least := (min_iff C cov).mp eq
    have same : C = fromLeft G L A :=
      (Set.eq_of_subset_of_ncard_le (contained L cov) (least _ (fromLeft_cover bip))).symm
    refine ⟨same, fun B hb => ?_⟩
    have h := least _ (fromLeft_cover (A := B) bip); rw [same] at h; have cb := canon_card bip hb
    change (B.ncard : ℤ) - (neighbors G B).ncard ≤ (A.ncard : ℤ) - (neighbors G A).ncard; omega
  · rintro ⟨eq, best⟩; have cov := eq ▸ fromLeft_cover (A := A) bip
    refine ⟨cov, (min_iff C cov).mpr ?_⟩; intro K hk
    let B := L \ K
    have hb : B ⊆ L := Set.sdiff_subset
    have cb := canon_card bip hb; have h := best B hb
    change (B.ncard : ℤ) - (neighbors G B).ncard ≤ (A.ncard : ℤ) - (neighbors G A).ncard at h
    have near : (fromLeft G L B).ncard ≤ K.ncard := Set.ncard_le_ncard (contained L hk)
    rw [eq]; omega

/-- **Tight matching-cover certificate.** For a matching and a vertex cover in any finite
simple graph, equality of their sizes is equivalent to two local checks: every selected
vertex is matched and no matched edge has two selected endpoints. Equality certifies both
maximum cardinality of the matching and minimum cardinality of the cover.

Source: Kita, [§2, Theorem 2.2, p. 3](https://arxiv.org/pdf/1606.08246v1#page=3),
for König's equality in bipartite graphs. The endpoint equality test applies to any
matching-cover pair and does not require the graph itself to be bipartite. -/
public theorem tight_certificate [Finite V] (hm : M.IsMatching) (hc : G.IsVertexCover C) :
    (M.edgeSet.ncard = C.ncard ↔ C ⊆ M.verts ∧ ∀ x y, M.Adj x y → x ∈ C → y ∉ C) ∧
    (M.edgeSet.ncard = C.ncard → IsMaximumMatching G M ∧ C.encard = G.vertexCoverNum) := by
  refine ⟨tight_iff hm hc, fun eq => ⟨⟨hm, fun _ hn => (weak hn hc).trans eq.ge⟩, ?_⟩⟩
  exact (min_iff C hc).mpr (fun _ hk => eq ▸ weak hm hk)

/-- **Which blocks an ideal records.** The block of a flexible vertex $x$ is in the ideal
of $C$ exactly when $x$ is excluded from the left-reversed coordinates of $C$. Thus a
left vertex of the block belongs to the cover and a right vertex does not.

Sources:
- Dulmage and Mendelsohn, *Coverings of Bipartite Graphs*,
  [Theorems 10–11, pp. 525–528](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00045569#page=9),
  describe the two complementary choices within each flexible block and the edges between blocks.
- Kita, [§2, Theorem 2.9, p. 4](https://arxiv.org/pdf/1606.08246v1#page=4), gives the
  complementary ideal description. -/
public theorem mem_idealEquiv_iff [Finite V] {L : Set V} (bip : G.IsBipartiteWith L Lᶜ)
    (hm : IsMaximumMatching G M) (C : Cover G L) (x : Flexible L M) :
    toAntisymmetrization (· ≤ ·) x ∈ idealEquiv bip hm C ↔ x.val ∉ L ∆ C.val :=
  mem_lower ((minimum_iff_admissible bip hm _).mp C.prop) x

/-- **Endpoints selected by an order-graph cover.** The lower set labeling a minimum
cover selects precisely its own elements on the left and all other elements on the right.

Sources:
- Herzog, Hibi and Ohsugi,
  [*Unmixed bipartite graphs and sublattices of the Boolean lattices*](https://doi.org/10.1007/s10801-009-0168-1),
  [§2, Lemma 2.1, pp. 3–4](https://arxiv.org/pdf/0806.1088v1#page=3), give this endpoint rule in
  both directions. Herzog and Hibi,
  [§3, Lemma 3.1, p. 9](https://arxiv.org/pdf/math/0307235v1#page=9), give the edge-ideal
  antecedent.
- For the general bipartite construction and classification, see Bérczi et al.,
  [§2.3, p. 5](https://arxiv.org/pdf/1612.08828v2#page=6), and Kita,
  [Theorem 2.9, p. 4](https://arxiv.org/pdf/1606.08246v1#page=4). -/
public theorem orderGraphEquiv_mem (P : Type*) [PartialOrder P] [Finite P]
    (I : LowerSet P) (i : P) :
    (Sum.inl i ∈ (orderGraphEquiv P I).val ↔ i ∈ I) ∧
    (Sum.inr i ∈ (orderGraphEquiv P I).val ↔ i ∉ I) := ⟨Iff.rfl, Iff.rfl⟩

end SimpleGraph.CoverLattice
