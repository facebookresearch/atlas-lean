/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Data.Fintype.Pi
import MathlibExt.Combinatorics.SimpleGraph.KonigMatchingCover

/-!
# Well-covered bipartite graphs

A perfect matching certifies well-coveredness when the two neighborhoods at each matched
edge are joined completely. The matching is derived from the graph, not assumed in the
characterization. The tree specialization identifies the extra vertices as pendant leaves.
-/
namespace SimpleGraph.WellCovered
variable {V : Type*} {G : SimpleGraph V}

/-- **Well-covered graphs.** Every two inclusion-maximal independent vertex sets have the
same cardinality. This compares all maximal sets, not just maximum independent sets.

Source: Rafael H. Villarreal, [*Unmixed bipartite graphs*, §1, p. 1](https://arxiv.org/pdf/math/0606479v2#page=1), well-coveredness. -/
@[expose] public def Uniform (G : SimpleGraph V) : Prop := ∀ ⦃I J :
    Set V⦄, Maximal G.IsIndepSet I → Maximal G.IsIndepSet J → Nonempty (I ≃ J)

private lemma same_size {I J : Set V} (u : Uniform G) (hi : Maximal G.IsIndepSet I) (hj :
    Maximal G.IsIndepSet J) : I.ncard = J.ncard := Nat.card_congr (u hi hj).some

private lemma equinum [Finite V] {I J : Set V} (h : I.ncard = J.ncard) : Nonempty (I ≃ J) := by
  classical
  let _ := Fintype.ofFinite I; let _ := Fintype.ofFinite J
  exact ⟨Fintype.equivOfCardEq (by simpa only [Set.fintypeCard_eq_ncard] using h)⟩

/-- **Complete neighborhoods across matched edges.** For a matched edge `xy`, every neighbor
of `x` must be joined to every neighbor of `y`. Both neighborhoods are taken in the original
graph, not in the matching subgraph.

Source: Rafael H. Villarreal, [*Unmixed bipartite graphs*, discussion of Ravindra’s criterion after Theorem 1.1, p. 2](https://arxiv.org/pdf/math/0606479v2#page=2). -/
@[expose] public def CompleteAcross (M : G.Subgraph) : Prop :=
    ∀ ⦃x y a b⦄, M.Adj x y → G.Adj x a → G.Adj y b → G.Adj a b

private lemma apart {I : Set V} (hi : G.IsIndepSet I) {u v : V} (hu : u ∈ I) (hv : v ∈ I) :
    ¬G.Adj u v := fun e => hi hu hv e.ne e

private lemma dominates {I : Set V} (hi : Maximal G.IsIndepSet I) {v : V} (hv : v ∉ I) :
    ∃ w ∈ I, G.Adj v w := by
  classical
  by_contra! no
  have extn : G.IsIndepSet (insert v I) := by
    intro x hx y hy ne; rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (ne rfl).elim
    · exact no y hy
    · exact fun h => no x hx h.symm
    · exact hi.1 hx hy ne
  exact hv (hi.2 extn (Set.subset_insert ..) (Set.mem_insert ..))

private lemma side_max {L R : Set V} (bi : G.IsBipartiteWith L R) (full : ∀ v, ∃ w, G.Adj v w) :
    Maximal G.IsIndepSet L := by
  have ind : G.IsIndepSet L := fun x hx y hy _ e => Set.disjoint_left.mp bi.disjoint hy
    (bi.mem_of_mem_adj hx e)
  refine ⟨ind, ?_⟩; intro I hi sub x hx; by_contra miss
  obtain ⟨y, e⟩ := full x; rcases bi.mem_of_adj e with h | h
  · exact miss h.1
  · exact apart hi hx (sub h.2) e

private lemma sides [Finite V] (bi : G.IsBipartite) (full : ∀ v, ∃ w, G.Adj v w) (u :
    Uniform G) : ∃ L : Set V, Maximal G.IsIndepSet L ∧ 2 * L.ncard = Nat.card V := by
  obtain ⟨L, R, lr⟩ := bi.exists_isBipartiteWith
  have comp : R = Lᶜ := by
    ext x; constructor
    · exact fun h => Set.disjoint_right.mp lr.disjoint h
    · intro h; obtain ⟨y, e⟩ := full x
      rcases lr.mem_of_adj e with q | q
      · exact (h q.1).elim
      · exact q.1
  have a := side_max lr full; have b := side_max lr.symm full; have k := same_size u a b
  refine ⟨L, a, ?_⟩; rw [comp] at k; have total := Set.ncard_add_ncard_compl L; omega

private noncomputable def mate {M : G.Subgraph} (p : M.IsPerfectMatching) (x : V) : V :=
    (Subgraph.isPerfectMatching_iff.mp p x).choose

private lemma mate_edge {M : G.Subgraph} (p : M.IsPerfectMatching) (x : V) : M.Adj x (mate p x) :=
    (Subgraph.isPerfectMatching_iff.mp p x).choose_spec.1

private lemma mate_eq {M : G.Subgraph} (p : M.IsPerfectMatching) {x y : V} (h : M.Adj x y) :
    mate p x = y := p.1.eq_of_adj_left (mate_edge p x) h

private lemma inv {M : G.Subgraph} (p : M.IsPerfectMatching) (x : V) : mate p (mate p x) = x :=
    mate_eq p (mate_edge p x).symm

private lemma inj {M : G.Subgraph} (p : M.IsPerfectMatching) : Function.Injective (mate p) :=
    Function.LeftInverse.injective (inv p)

private lemma image_sub {M : G.Subgraph} (p : M.IsPerfectMatching) {I : Set V} (h :
    G.IsIndepSet I) : mate p '' I ⊆ Iᶜ := by
  rintro y ⟨x, hx, rfl⟩ hy; exact apart h hx hy (M.adj_sub (mate_edge p x))

private lemma image_eq [Finite V] {M : G.Subgraph} (p : M.IsPerfectMatching) {I : Set V} (h :
    G.IsIndepSet I) (size : 2 * I.ncard = Nat.card V) : mate p '' I = Iᶜ := by
  apply Set.eq_of_subset_of_ncard_le (image_sub p h)
  rw [Set.ncard_image_of_injective _ (inj p)]; have := Set.ncard_add_ncard_compl I; omega

private lemma count_verts [Finite V] {M : G.Subgraph} (hm : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V
  have img := M.image_coe_edgeSet_coe
  have num := Set.ncard_image_of_injective M.coe.edgeSet (Sym2.map.injective Subtype.val_injective)
  rw [img] at num
  let (x : M.verts) : Fintype (M.coe.neighborSet x) := Subtype.fintype _
  rw [num, ← Set.fintypeCard_eq_ncard, Set.ncard_eq_toFinset_card']
  calc
    _ = ∑ _x : M.verts, (1 : ℕ) := by simp
    _ = ∑ x : M.verts, M.coe.degree x := by
      apply Finset.sum_congr rfl; intro x _; symm; apply degree_eq_one_iff_existsUnique_adj.mpr
      obtain ⟨y, xy, unique⟩ := hm x.property
      exact ⟨⟨y, M.edge_vert xy.symm⟩, xy, fun w hw => Subtype.ext (unique w hw)⟩
    _ = _ := M.coe.sum_degrees_eq_twice_card_edges

private lemma perfect [Finite V] (bi : G.IsBipartite) (full : ∀ v, ∃ w, G.Adj v w) (u :
    Uniform G) : ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  obtain ⟨L, hL, half⟩ := sides bi full u
  -- The two parts are maximal. A tight matching and cover must therefore span.
  obtain ⟨M, C, hm, cover, eq⟩ :=
    MathlibExt.Combinatorics.SimpleGraph.KonigMatchingCoverWanted.konig_matching_cover_general G bi
  obtain ⟨I, inc, hI⟩ := exists_maximal_ge_of_wellFoundedGT G.IsIndepSet Cᶜ
    (G.isIndepSet_compl_iff_isVertexCover.mpr cover)
  have bound := Set.ncard_le_ncard inc
  have size := same_size u hI hL; have tt := Set.ncard_add_ncard_compl C; have mc := count_verts hm
  have all : M.verts = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    (by rw [Set.ncard_univ]; omega)
  exact ⟨M, hm, Subgraph.isSpanning_iff.mpr all⟩

private lemma hits [Finite V] {M : G.Subgraph} (p : M.IsPerfectMatching) {I : Set V} (hi :
    G.IsIndepSet I) (half : 2 * I.ncard = Nat.card V) {x y : V}
      (xy : M.Adj x y) : x ∈ I ∨ y ∈ I := by
  by_cases m : x ∈ I
  · exact Or.inl m
  obtain ⟨w, hw, eq⟩ := (image_eq p hi half).superset m
  have wy : w = y := by rw [← inv p w, eq, mate_eq p xy]
  exact Or.inr (wy ▸ hw)

private lemma ind_pair {a b : V} (no : ¬G.Adj a b) : G.IsIndepSet ({a, b} : Set V) := by
  intro i hi j hj ne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact (ne rfl).elim
  · exact no
  · exact fun e => no e.symm
  · exact (ne rfl).elim

private lemma neighborhoods [Finite V] (bi : G.IsBipartite) (u : Uniform G) {M : G.Subgraph} (p :
    M.IsPerfectMatching) : CompleteAcross M := by
  have full (x : V) : ∃ w, G.Adj x w := ⟨mate p x, M.adj_sub (mate_edge p x)⟩
  obtain ⟨L, hL, half⟩ := sides bi full u; intro x y a b xy xa yb; by_contra no
  have pair := ind_pair no
  obtain ⟨I, inc, hI⟩ := exists_maximal_ge_of_wellFoundedGT G.IsIndepSet _ pair
  have ab : a ∈ I ∧ b ∈ I := ⟨inc (by simp), inc (by simp)⟩
  rcases hits p hI.1 (by rw [same_size u hI hL, half]) xy with hx | hy
  · exact apart hI.1 hx ab.1 xa
  · exact apart hI.1 hy ab.2 yb

-- Each maximal independent set contains exactly one endpoint of every matched edge; no
-- bipartiteness assumption is needed.
/-- **Every maximal independent set meets exactly half the vertices.** In a finite graph with a
perfect matching `M` such that, for each matched edge `xy`, every neighbor of `x` is adjacent to
every neighbor of `y`, every maximal independent set contains exactly half of the vertices.

Source: Villarreal, [proof of Theorem 1.1, p. 2](https://arxiv.org/pdf/math/0606479v2#page=2), counting one vertex per matched edge. -/
public theorem cert_size [Finite V] {M : G.Subgraph} (p : M.IsPerfectMatching) (h :
    CompleteAcross M) {I : Set V} (hi : Maximal G.IsIndepSet I) : 2 * I.ncard = Nat.card V := by
  classical
  have onto : Iᶜ ⊆ mate p '' I := by
    intro x hx; let y := mate p x; have xy : M.Adj x y := mate_edge p x
    have mem : y ∈ I := by
      by_contra no
      obtain ⟨a, ha, xa⟩ := dominates hi hx
      obtain ⟨b, hb, yb⟩ := dominates hi no; exact apart hi.1 ha hb (h xy xa yb)
    exact ⟨y, mem, inv p x⟩
  have same := congrArg Set.ncard (Set.Subset.antisymm (image_sub p hi.1) onto)
  rw [Set.ncard_image_of_injective _ (inj p)] at same; have := Set.ncard_add_ncard_compl I; omega

-- It cannot meet an edge twice, so this characterizes the sets themselves and not just their size.
/-- **Maximal independent sets are matching transversals.** In a finite graph with a perfect
matching `M` such that, for each matched edge `xy`, every neighbor of `x` is adjacent to every
neighbor of `y`, an independent set is maximal exactly when it contains an endpoint of every edge of
`M`.

Source: Villarreal, [proof of Theorem 1.1, p. 2](https://arxiv.org/pdf/math/0606479v2#page=2), one endpoint per pair. -/
public theorem maximal_iff_hits [Finite V] {M : G.Subgraph} (p : M.IsPerfectMatching) (h :
    CompleteAcross M) {I : Set V} (hi : G.IsIndepSet I) : Maximal G.IsIndepSet I ↔
      ∀ ⦃x y⦄, M.Adj x y → x ∈ I ∨ y ∈ I := by
  refine ⟨fun m _ _ e => hits p hi (cert_size p h m) e, ?_⟩
  intro all; refine ⟨hi, ?_⟩; intro J hj sub x hx
  exact (all (mate_edge p x)).resolve_right (fun hy => apart hj hx (sub hy) (M.adj_sub
    (mate_edge p x)))

-- The empty graph on no vertices is allowed.
/-- **Perfect-matching characterization of well-covered bipartite graphs.** A finite bipartite graph
without isolated vertices is well-covered if and only if it has a perfect matching such that, for
each matched edge `xy`, every neighbor of `x` is adjacent to every neighbor of `y`.

Source: Rafael H. Villarreal, [*Unmixed bipartite graphs*, Theorem 1.1 and the paragraph after its
proof, p. 2](https://arxiv.org/pdf/math/0606479v2#page=2), stated there for unmixed graphs, which
are the well-covered graphs by the complementation remark on p. 1. -/
public theorem uniform_iff [Finite V] (bi : G.IsBipartite) (full : ∀ v, ∃ w, G.Adj v w) :
    Uniform G ↔ ∃ M : G.Subgraph, M.IsPerfectMatching ∧ CompleteAcross M := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨M, p⟩ := perfect bi full h; exact ⟨M, p, neighborhoods bi h p⟩
  · rintro ⟨M, p, h⟩ I J hi hj
    have := cert_size p h hi; have := cert_size p h hj; exact equinum (by omega)

-- The forward implication needs bipartiteness: a complete graph on four vertices is well-covered
-- but fails that test.
/-- **Any perfect matching tests well-coveredness in a finite bipartite graph.** For a finite
bipartite graph with a perfect matching `M`, the graph is well-covered if and only if, for each
matched edge `xy`, every neighbor of `x` is adjacent to every neighbor of `y`.

Source: Rafael H. Villarreal, [*Unmixed bipartite graphs*, Theorem 1.1, p. 2](https://arxiv.org/pdf/math/0606479v2#page=2). -/
public theorem uniform_iff_across [Finite V] (bi : G.IsBipartite) {M : G.Subgraph} (p :
    M.IsPerfectMatching) : Uniform G ↔ CompleteAcross M := by
  refine ⟨fun u => neighborhoods bi u p, ?_⟩
  intro h I J hi hj
  have := cert_size p h hi; have := cert_size p h hj
  exact equinum (by omega)

/-- **Matched-pair relation on one side.** For a set `L` of vertices and a perfect matching `M`
(with proof `p`), `pairRel L p i j` holds for `i`, `j` in `L` when `i` is adjacent to the vertex
matched with `j` in `M`.

Source: Rafael H. Villarreal, [*Unmixed bipartite graphs*, Theorem 1.1, p. 2](https://arxiv.org/pdf/math/0606479v2#page=2). -/
public def pairRel (L : Set V) {M : G.Subgraph} (p : M.IsPerfectMatching) (i j : L) : Prop :=
    G.Adj i (mate p j)

-- This holds because the edge from `i` to its partner belongs to the perfect matching.
/-- **The diagonal of the indexed relation.** For a set `L` of vertices and a perfect matching `M`
(with proof `p`), every `i` in `L` satisfies `pairRel L p i i`.

Source: Rafael H. Villarreal, [*Unmixed bipartite graphs*, Theorem 1.1, p. 2](https://arxiv.org/pdf/math/0606479v2#page=2). -/
public theorem pairRel_refl (L : Set V) {M : G.Subgraph} (p : M.IsPerfectMatching) (i : L) :
    pairRel L p i i := M.adj_sub (mate_edge p i)

-- Reflexivity is the separate `pairRel_refl`; no antisymmetry or uniqueness of the perfect matching
-- is asserted.
/-- **The indexed adjacency relation is transitive exactly in the well-covered case.** Let `G` be a
finite graph, bipartite with parts `L` and `R`, and `p` a proof that `M` is a perfect matching. Then
`pairRel L p` is transitive exactly when `G` is well-covered.

Source: Rafael H. Villarreal, [*Unmixed bipartite graphs*, Theorem 1.1, p. 2](https://arxiv.org/pdf/math/0606479v2#page=2). -/
public theorem uniform_iff_transitive [Finite V] {L R : Set V} (bi : G.IsBipartiteWith L R) {M :
    G.Subgraph} (p : M.IsPerfectMatching) : Uniform G ↔ ∀ i j k : L, pairRel L p i j →
      pairRel L p j k → pairRel L p i k := by
  rw [uniform_iff_across bi.isBipartite p]; constructor
  · intro h i j k ij jk; exact (h (mate_edge p j) jk ij.symm).symm
  · intro trans
    have close {x y a b : V} (lx : x ∈ L) (xy : M.Adj x y) (xa : G.Adj x a)
      (yb : G.Adj y b) : G.Adj a b := by
      have ry := bi.mem_of_mem_adj lx (M.adj_sub xy); have ra := bi.mem_of_mem_adj lx xa
      have lb := bi.symm.mem_of_mem_adj ry yb
      have la := bi.symm.mem_of_mem_adj ra (M.adj_sub (mate_edge p a))
      have h := trans ⟨b, lb⟩ ⟨x, lx⟩ ⟨mate p a, la⟩
      simp only [pairRel, mate_eq p xy, inv] at h; exact (h yb.symm xa).symm
    intro x y a b xy xa yb; rcases bi.mem_of_adj (M.adj_sub xy) with h | h
    · exact close h.1 xy xa yb
    · exact (close h.2 xy.symm yb xa).symm

/-- **A perfect matching bijects the two parts.** Assign each left vertex the right vertex
on its matched edge. The inverse sends each right vertex back along the same edge.

Source: Villarreal, [Theorem 1.1(a), p. 2](https://arxiv.org/pdf/math/0606479v2#page=2), simultaneous indexing of the parts. -/
public noncomputable def rightLabel {L R : Set V} (bi : G.IsBipartiteWith L R) {M : G.Subgraph}
    (p : M.IsPerfectMatching) : L ≃ R where
  toFun x := ⟨mate p x, bi.mem_of_mem_adj x.property (M.adj_sub (mate_edge p x))⟩
  invFun y := ⟨mate p y, bi.symm.mem_of_mem_adj y.property (M.adj_sub (mate_edge p y))⟩
  left_inv x := Subtype.ext (inv p x)
  right_inv y := Subtype.ext (inv p y)

/-- **The right label identifies the matched edge.** For a graph bipartite with parts `L` and `R`
and a perfect matching `M`, each `i` in `L` is matched in `M` with `rightLabel bi p i`.

Source: Villarreal, [Theorem 1.1(a), p. 2](https://arxiv.org/pdf/math/0606479v2#page=2). -/
public theorem matched_label {L R : Set V} (bi : G.IsBipartiteWith L R) {M : G.Subgraph} (p :
    M.IsPerfectMatching) (i : L) : M.Adj i (rightLabel bi p i) := mate_edge p i

/-- **Reading the indexed relation.** An index relation holds precisely when the original
left vertex is adjacent to the right vertex with the specified label.

Source: Villarreal, [Theorem 1.1(b), p. 2](https://arxiv.org/pdf/math/0606479v2#page=2). -/
public theorem pairRel_iff {L R : Set V} (bi : G.IsBipartiteWith L R) {M : G.Subgraph} (p :
    M.IsPerfectMatching) (i j : L) : pairRel L p i j ↔ G.Adj i (rightLabel bi p j) := Iff.rfl

private def ofPartner (f : V → V) (invf : Function.Involutive f) (edge : ∀ v, G.Adj v (f v)) :
    G.Subgraph where
  verts := Set.univ
  Adj x y := f x = y
  symm := ⟨fun x _ eq => eq ▸ invf x⟩
  adj_sub := fun {x _} eq => eq ▸ edge x
  edge_vert := fun _ => trivial

-- Repeated indices need not be excluded: their implications follow from the diagonal or are
-- tautologies.
/-- **Villarreal's labeling criterion.** Let `G` be a finite graph, bipartite with parts `L` and
`R`, without isolated vertices. Then `G` is well-covered exactly when there is a bijection `e` from
`L` to `R` such that every `i` is adjacent to `e i`, and whenever `i` is adjacent to `e j` and `j`
to `e k`, `i` is adjacent to `e k`.

Source: Villarreal, [Theorem 1.1, p. 2](https://arxiv.org/pdf/math/0606479v2#page=2), stated there
for unmixed graphs, which are the well-covered graphs by the complementation remark on p. 1. -/
public theorem uniform_iff_labeling [Finite V] {L R : Set V} (bi : G.IsBipartiteWith L R) (full :
    ∀ v, ∃ w, G.Adj v w) : Uniform G ↔ ∃ e : L ≃ R, (∀ i : L, G.Adj i (e i)) ∧
      ∀ i j k : L, G.Adj i (e j) → G.Adj j (e k) → G.Adj i (e k) := by
  classical
  constructor
  · intro h; obtain ⟨M, p⟩ := perfect bi.isBipartite full h
    exact ⟨rightLabel bi p, fun i => M.adj_sub (matched_label bi p i),
      (uniform_iff_transitive bi p).mp h⟩
  · rintro ⟨e, diagonal, trans⟩
    have right (x : V) (no : x ∉ L) : x ∈ R := by
      obtain ⟨w, edge⟩ := full x; exact (bi.mem_of_adj edge).elim (fun q => (no q.1).elim) And.left
    let f (x : V) : V := if hx : x ∈ L then e ⟨x, hx⟩ else e.symm ⟨x, right x hx⟩
    have left (i : L) : f i = (e i).val := dite_eq_left i.property
    have other (j : R) : f j = (e.symm j).val := dite_eq_right
      (Set.disjoint_right.mp bi.disjoint j.property)
    have both (x : V) : (∃ i : L, i.val = x) ∨ (∃ j : R, j.val = x) := by
      by_cases hx : x ∈ L
      · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
      · exact Or.inr ⟨⟨x, right x hx⟩, rfl⟩
    have invf : Function.Involutive f := by
      intro x; rcases both x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [left, other, e.symm_apply_apply]
      · rw [other, left, e.apply_symm_apply]
    have edge (x : V) : G.Adj x (f x) := by
      rcases both x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [left]; exact diagonal i
      · rw [other]; simpa using (diagonal (e.symm j)).symm
    let M := ofPartner f invf edge
    have p : M.IsPerfectMatching := Subgraph.isPerfectMatching_iff.mpr (fun x =>
      ⟨f x, rfl, fun y eq => Eq.symm (show f x = y from eq)⟩)
    apply (uniform_iff_transitive bi p).mpr; intro i j k
    have lab (v : L) : mate p v = (e v).val := (mate_eq p (show M.Adj v (f v) from
      rfl)).trans (left v)
    simpa only [pairRel, lab] using trans i j k

/-- **One leaf on every matched edge.** `Pendant M` holds when, for each edge `xy` of `M`, at least
one of `x` and `y` has no neighbor in the original graph other than the other endpoint.

Source: Villarreal, [Corollary 1.2, pp. 2–3](https://arxiv.org/pdf/math/0606479v2#page=2), degree-one endpoints. -/
@[expose] public def Pendant (M : G.Subgraph) : Prop := ∀ ⦃x y⦄, M.Adj x y →
    (∀ a, G.Adj x a → a = y) ∨ (∀ b, G.Adj y b → b = x)

private lemma pendant_across {M : G.Subgraph} (h : Pendant M) : CompleteAcross M := by
  intro x y a b xy xa yb; rcases h xy with l | r
  · exact (l a xa) ▸ yb
  · exact (r b yb) ▸ xa.symm

private lemma across_pendant (ac : G.IsAcyclic) {M : G.Subgraph} (h : CompleteAcross M) :
    Pendant M := by
  intro x y xy; by_contra! bad; obtain ⟨⟨a, xa, ay⟩, b, yb, bx⟩ := bad
  have ab := h xy xa yb; let p := ((yb.symm.toWalk.cons ab).cons xa)
  have path : p.IsPath := by
    apply Walk.IsPath.mk'
    change [x, a, b, y].Nodup; simp [xa.ne, bx.symm, (M.adj_sub xy).ne, ab.ne, ay, yb.ne.symm]
  have eq := ac.subsingleton_path x y |>.elim (⟨p, path⟩ : G.Path x y) (Path.singleton
    (M.adj_sub xy))
  have len := congrArg (fun q : G.Path x y => q.val.length) eq; change 3 = 1 at len; omega

-- In a well-covered tree no matched edge can have further neighbors at both ends: completing those
-- neighborhoods would create a second simple path between the endpoints.
/-- **Well-covered trees are precisely the trees with a pendant perfect matching.** A finite tree
with at least two vertices is well-covered exactly when it has a perfect matching each of whose
edges has an endpoint with no other neighbor.

Source: Villarreal, [Corollary 1.2, pp. 2–3](https://arxiv.org/pdf/math/0606479v2#page=2), including the two-vertex tree here. -/
public theorem tree_iff_pendant [Finite V] [Nontrivial V] (tree : G.IsTree) : Uniform G ↔ ∃ M :
    G.Subgraph, M.IsPerfectMatching ∧ Pendant M := by
  have full (v : V) : ∃ w, G.Adj v w := by
    obtain ⟨w, ne⟩ := exists_ne v
    obtain ⟨q⟩ := tree.connected v w; exact ⟨q.snd, q.adj_snd (Walk.not_nil_of_ne ne.symm)⟩
  rw [uniform_iff tree.isBipartite full]
  exact ⟨fun ⟨M, p, h⟩ => ⟨M, p, across_pendant tree.isAcyclic h⟩, fun ⟨M, p, h⟩ => ⟨M, p,
    pendant_across h⟩⟩

/-- **Attach one new leaf at each vertex.** A false tag marks a core vertex and a true
tag its private leaf. The core keeps exactly the adjacencies of the input graph.

Source: construction for Villarreal, [Corollary 1.2, pp. 2–3](https://arxiv.org/pdf/math/0606479v2#page=2). -/
@[expose] public def corona (H : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj a b := (a.2 = false ∧ b.2 = false ∧ H.Adj a.1 b.1) ∨ (a.1 = b.1 ∧ a.2 ≠ b.2)
  symm := ⟨fun _ _ h => h.elim (fun ⟨a, b, e⟩ => Or.inl ⟨b, a, e.symm⟩) (fun ⟨i, j⟩ => Or.inr
    ⟨i.symm, j.symm⟩)⟩
  loopless := ⟨fun a => by simp⟩

private def stalks (H : SimpleGraph V) : (corona H).Subgraph where
  verts := Set.univ
  Adj a b := a.1 = b.1 ∧ a.2 ≠ b.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  adj_sub := Or.inr
  edge_vert := fun _ => trivial

private lemma stalks_perfect (H : SimpleGraph V) : (stalks H).IsPerfectMatching := by
  apply Subgraph.isPerfectMatching_iff.mpr; rintro ⟨i, t⟩; refine ⟨(i, !t), ?_, ?_⟩
  · exact ⟨rfl, by change t ≠ !t; cases t <;> decide⟩
  · rintro ⟨j, s⟩ ⟨eq, ne⟩; change i = j at eq; subst j; cases t <;> cases s <;> simp_all

private lemma stalks_pendant (H : SimpleGraph V) : Pendant (stalks H) := by
  rintro ⟨i, t⟩ ⟨j, s⟩ ⟨eq, ne⟩; change i = j at eq; subst j
  have leaf {a : V × Bool} (e : (corona H).Adj (i, true) a) : a = (i, false) := by
    obtain ⟨k, b⟩ := a; cases b <;> simp_all [corona]
  cases t <;> cases s
  · exact (ne rfl).elim
  · exact Or.inr (fun _ => leaf)
  · exact Or.inl (fun _ => leaf)
  · exact (ne rfl).elim

-- Its pendant perfect matching pairs each core vertex with its own new leaf; the core need not be a
-- tree.
/-- **Every leaf corona is well-covered.** For every graph `H` on a finite vertex type, `corona H`
is well-covered.

Source: derived from the matched-neighborhood argument in Villarreal, [p. 2](https://arxiv.org/pdf/math/0606479v2#page=2). -/
public theorem corona_uniform [Finite V] (H : SimpleGraph V) : Uniform (corona H) := by
  intro I J hi hj
  have h := pendant_across (stalks_pendant H)
  have := cert_size (stalks_perfect H) h hi
  have := cert_size (stalks_perfect H) h hj; exact equinum (by omega)

private lemma relabel {W : Type*} [Finite W] {H : SimpleGraph W} (e : G ≃g H) (h : Uniform G) :
    Uniform H := by
  have pre {I : Set W} (hi : Maximal H.IsIndepSet I) : Maximal G.IsIndepSet (e ⁻¹' I) := by
    refine ⟨fun a ha b hb ne adj => apart hi.1 ha hb (e.map_rel_iff.mpr adj), ?_⟩
    intro J hj sub x hx; change e x ∈ I; apply hi.2 (y := e '' J) _ _ ⟨x, hx, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ne adj; exact apart hj ha hb (e.map_rel_iff.mp adj)
    · intro w hw; refine ⟨e.symm w, sub ?_, e.apply_symm_apply w⟩; simpa using hw
  intro I J hi hj
  have eq := same_size h (pre hi) (pre hj); have card (S : Set W) : (e ⁻¹' S).ncard = S.ncard := by
    rw [← Set.ncard_image_of_injective _ e.injective, Set.image_preimage_eq _ e.surjective]
  apply equinum; simpa only [card] using eq

private lemma choose_core {M : G.Subgraph} (p : M.IsPerfectMatching) (pend : Pendant M) (bi :
    G.IsBipartite) : ∃ C : Set V, (∀ x, mate p x ∈ C ↔ x ∉ C) ∧ ∀ x ∈ C, ∀ z, G.Adj (mate p x) z →
      z = x := by
  classical
  obtain ⟨L, R, lr⟩ := bi.exists_isBipartiteWith
  let leaf (x : V) := ∀ z, G.Adj x z → z = mate p x
  -- Choose the non-leaf as core. When both endpoints are leaves, use the left side.
  let C : Set V := {x | leaf (mate p x) ∧ (¬leaf x ∨ x ∈ L)}
  refine ⟨C, ?_, ?_⟩
  · intro x
    have has : leaf x ∨ leaf (mate p x) := by simpa only [leaf, inv] using pend (mate_edge p x)
    have cross := lr.mem_of_adj (M.adj_sub (mate_edge p x)); have side : mate p x ∈ L ↔ x ∉ L := by
      rcases cross with h | h
      · simp [h.1, Set.disjoint_right.mp lr.disjoint h.2]
      · simp [h.2, Set.disjoint_right.mp lr.disjoint h.1]
    change (leaf (mate p (mate p x)) ∧ (¬leaf (mate p x) ∨ mate p x ∈ L)) ↔ ¬(leaf (mate p x) ∧
      (¬leaf x ∨ x ∈ L))
    rw [inv, side]; tauto
  · intro x hx z e; have eq := hx.1 z e; simpa only [inv] using eq

private lemma realize {M : G.Subgraph} (p : M.IsPerfectMatching) {C : Set V} (flip :
    ∀ x, mate p x ∈ C ↔ x ∉ C) (leaf : ∀ x ∈ C, ∀ z, G.Adj (mate p x) z → z =
      x) : Nonempty (corona (G.induce C) ≃g G) := by
  classical
  let f (v : C × Bool) : V := if v.2 then mate p v.1 else v.1
  have outside (x : C) : mate p x ∉ C := fun h => (flip x).mp h x.property
  have different (x y : C) : (x : V) ≠ mate p y := fun h => outside y (h ▸ x.property)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x, i⟩ ⟨y, j⟩ h
      cases i <;> cases j <;> simp only [f, ite_true, ite_false, Bool.false_eq_true,
        Prod.mk.injEq, and_true, and_false] at *
      · exact Subtype.ext h
      · exact (different x y h).elim
      · exact (different y x h.symm).elim
      · exact Subtype.ext (inj p h)
    · intro x; by_cases hx : x ∈ C
      · exact ⟨(⟨x, hx⟩, false), rfl⟩
      · exact ⟨(⟨mate p x, (flip x).mpr hx⟩, true), inv p x⟩
  refine ⟨{ toEquiv := Equiv.ofBijective f bij, map_rel_iff' := ?_ }⟩
  rintro ⟨x, i⟩ ⟨y, j⟩; change G.Adj (f (x, i)) (f (y, j)) ↔ _
  have cross (u v : C) : G.Adj u (mate p v) ↔ u = v :=
    ⟨fun e => Subtype.ext (leaf v v.property _ e.symm), fun h => h ▸ M.adj_sub (mate_edge p u)⟩
  have never (u v : C) : ¬G.Adj (mate p u) (mate p v) :=
    fun e => different u v (leaf u u.property _ e).symm
  cases i <;> cases j
  · change G.Adj x.val y.val ↔ _; simp [corona]
  · change G.Adj x.val (mate p y) ↔ _; simpa [corona] using cross x y
  · change G.Adj (mate p x) y.val ↔ _
    rw [adj_comm, cross y x]; simpa [corona] using (eq_comm (a := y) (b := x))
  · change G.Adj (mate p x) (mate p y) ↔ _; simp [corona, never]

private lemma base_tree {W : Type*} {H : SimpleGraph W} (tree : G.IsTree) (e : corona H ≃g G) :
    H.IsTree := by
  have t := e.isTree_iff.mpr tree
  have shrink {a b : W × Bool} (p : (corona H).Walk a b) : H.Reachable a.1 b.1 := by
    induction p with
    | nil => exact .rfl
    | cons ed _ ih =>
      rcases ed with ⟨_, _, step⟩ | ⟨eq, _⟩
      · exact step.reachable.trans ih
      · exact eq ▸ ih
  let core : H →g corona H := ⟨fun x => (x, false), fun ed => Or.inl ⟨rfl, rfl, ed⟩⟩
  have : Nonempty W := t.connected.nonempty.map Prod.fst
  refine ⟨⟨fun x y => shrink ((t.connected (x, false) (y, false)).some)⟩, t.isAcyclic.comap core
    (fun _ _ eq => congrArg Prod.fst eq)⟩

-- No particular labeling or canonical choice at the two-vertex tree is required.
/-- **Corona classification of well-covered trees.** A finite tree `G` with at least two vertices is
well-covered exactly when, for some set `C` of its vertices inducing a subtree, `G` is isomorphic to
the corona of that induced subtree, obtained by adjoining one new leaf to each vertex.

Source: derived from Villarreal, [Corollary 1.2, pp. 2–3](https://arxiv.org/pdf/math/0606479v2#page=2). -/
public theorem tree_iff_corona [Finite V] [Nontrivial V] (tree : G.IsTree) : Uniform G ↔ ∃ C :
    Set V, (G.induce C).IsTree ∧ Nonempty (corona (G.induce C) ≃g G) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨M, p, pend⟩ := (tree_iff_pendant tree).mp h
    obtain ⟨C, flip, leaf⟩ := choose_core p pend tree.isBipartite
    obtain ⟨e⟩ := realize p flip leaf; exact ⟨C, base_tree tree e, ⟨e⟩⟩
  · rintro ⟨C, _, ⟨e⟩⟩; exact relabel e (corona_uniform _)

private lemma min_iff {S : Set V} : Minimal G.IsVertexCover Sᶜ ↔ Maximal G.IsIndepSet S := by
  constructor
  · intro h; refine ⟨isVertexCover_compl.mp h.1, ?_⟩; intro I hi inc
    have sub := h.2 (isVertexCover_compl.mpr hi) (Set.compl_subset_compl.mpr inc)
    exact Set.compl_subset_compl.mp sub
  · intro h; refine ⟨isVertexCover_compl.mpr h.1, ?_⟩; intro C hc sub
    have inc : S ⊆ Cᶜ := by simpa using Set.compl_subset_compl.mpr sub
    have i := h.2 (isIndepSet_compl_iff_isVertexCover.mpr hc) inc
    simpa using Set.compl_subset_compl.mpr i

/-- **Minimal versus minimum vertex covers.** In a well-covered finite graph every
inclusion-minimal vertex cover has minimum cardinality among all vertex covers, and this
property characterizes well-coveredness even without bipartiteness.

Source: Villarreal, [§1, p. 1](https://arxiv.org/pdf/math/0606479v2#page=1), complementation between minimal covers and maximal independent sets. -/
public theorem uniform_iff_minimum [Finite V] : Uniform G ↔ ∀ ⦃C D :
    Set V⦄, Minimal G.IsVertexCover C → G.IsVertexCover D → C.ncard ≤ D.ncard := by
  constructor
  · intro u C D hc hd; have maxC : Maximal G.IsIndepSet Cᶜ := min_iff.mp (by simpa using hc)
    obtain ⟨I, inc, hI⟩ := exists_maximal_ge_of_wellFoundedGT G.IsIndepSet Dᶜ
      (G.isIndepSet_compl_iff_isVertexCover.mpr hd)
    have k := same_size u maxC hI
    have le := Set.ncard_le_ncard inc
    have := Set.ncard_add_ncard_compl C; have := Set.ncard_add_ncard_compl D; omega
  · intro test I J hi hj
    have h := test (min_iff.mpr hi) (isVertexCover_compl.mpr hj.1)
    have k := test (min_iff.mpr hj) (isVertexCover_compl.mpr hi.1)
    have := Set.ncard_add_ncard_compl I
    have := Set.ncard_add_ncard_compl J; exact equinum (by omega)

-- This size bound does not require bipartiteness and alone need not disprove well-coveredness.
/-- **The obstruction from a missing cross edge.** In a finite graph with a perfect matching `M`, if
`xy` is an edge of `M`, `x` is adjacent to `a`, `y` is adjacent to `b`, and `a` and `b` are not
adjacent, then some maximal independent set contains `a` and `b`, contains neither `x` nor `y`, and
has fewer than half of the vertices.

Source: Villarreal, [proof of Theorem 1.1, p. 2](https://arxiv.org/pdf/math/0606479v2#page=2), extending the nonadjacent pair. -/
public theorem small_of_missing [Finite V] {M : G.Subgraph} (p : M.IsPerfectMatching) {x y a b :
    V} (xy : M.Adj x y) (xa : G.Adj x a) (yb : G.Adj y b) (no : ¬G.Adj a b) : ∃ I : Set V,
      Maximal G.IsIndepSet I ∧ a ∈ I ∧ b ∈ I ∧ x ∉ I ∧ y ∉ I ∧ 2 * I.ncard < Nat.card V := by
  obtain ⟨I, inc, hI⟩ := exists_maximal_ge_of_wellFoundedGT G.IsIndepSet _ (ind_pair no)
  have ha : a ∈ I := inc (by simp); have hb : b ∈ I := inc (by simp)
  have hx : x ∉ I := fun m => apart hI.1 m ha xa; have hy : y ∉ I := fun m => apart hI.1 m hb yb
  refine ⟨I, hI, ha, hb, hx, hy, ?_⟩
  have strict : mate p '' I ⊂ Iᶜ := (image_sub p hI.1).ssubset_of_ne (by
    intro eq; obtain ⟨z, hz, hit⟩ := eq.superset hx
    have zy : z = y := by rw [← inv p z, hit, mate_eq p xy]
    exact hy (zy ▸ hz))
  have bound := Set.ncard_lt_ncard strict; rw [Set.ncard_image_of_injective _ (inj p)] at bound
  have := Set.ncard_add_ncard_compl I; omega

-- It does not enumerate maximal independent sets.
/-- **Finite local test for a supplied matching.** For a finite vertex type, `checkAcross M` is
`true` exactly when, for all vertices `x`, `y`, `a`, `b` such that `xy` is an edge of `M`, `x` is
adjacent to `a` and `y` is adjacent to `b`, also `a` is adjacent to `b`; that is, it decides
`CompleteAcross M`.

Source: Villarreal, [Theorem 1.1 and the discussion of Ravindra's criterion, p. 2](https://arxiv.org/pdf/math/0606479v2#page=2); finite verification. -/
@[expose] public def checkAcross [Fintype V] [DecidableRel G.Adj] (M :
    G.Subgraph) [DecidableRel M.Adj] : Bool := decide (∀ x y a b : V, M.Adj x y → G.Adj x a →
      G.Adj y b → G.Adj a b)

-- The matching is a genuine graph subgraph, not an assumed ordering of its edges.
/-- **Correctness of the matching test.** For a finite bipartite graph with a perfect matching `M`,
`checkAcross M` is `true` exactly when the graph is well-covered.

Source: Villarreal, [Theorem 1.1, p. 2](https://arxiv.org/pdf/math/0606479v2#page=2); consequence for the executable criterion. -/
public theorem checkAcross_iff [Fintype V] [DecidableRel G.Adj] {M :
    G.Subgraph} [DecidableRel M.Adj] (bi : G.IsBipartite)
      (p : M.IsPerfectMatching) : checkAcross M = true ↔ Uniform G := by
  rw [uniform_iff_across bi p, checkAcross, decide_eq_true_eq]
  exact ⟨fun h x y a b => h x y a b, fun h x y a b => @h x y a b⟩

end SimpleGraph.WellCovered
