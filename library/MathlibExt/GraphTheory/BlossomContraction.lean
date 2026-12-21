/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Contraction
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import MathlibExt.Combinatorics.Matching.GallaiEdmonds

/-!
# The base of a blossom and its contracted matching

An edge of the ambient graph between two vertices of a blossom need not be a cycle edge. For
matching edges the distinction disappears: a non-base vertex already uses its unique partner
on the cycle. The base is defined using only cycle edges and need not be missed by the whole
matching. Shrinking retains its possible matching edge to an outside vertex.
-/

public section

namespace MathlibExt.Combinatorics.Matching

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} (M : G.Subgraph)

/-- **Alternating forest of a matching.**
For subgraphs $M$ and $F$ of a simple graph, $F$ is a forest
with exactly one vertex outside $V(M)$ per component, its root. Every simple path from a root
starts with an edge outside $M$ if nonempty and alternates thereafter. Each edge of $M$ meeting
$V(F)$ lies in $F$. When $M$ is a matching, the roots are its missed vertices in $F$.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§§4.1–4.3, pp. 454–455](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=6),
for planted trees; the forest condition applies component by component. -/
@[expose] def IsMatchingForest (F : G.Subgraph) : Prop :=
  F.coe.IsAcyclic ∧ (∀ x : F.verts, ∃! r : F.verts, F.coe.Reachable r x ∧ (r : V) ∉ M.verts) ∧
    (∀ (r x : F.verts), (r : V) ∉ M.verts → ∀ p : F.coe.Path r x,
      ∀ (i : ℕ) (_ : i < p.val.length),
        M.Adj (p.val.getVert i) (p.val.getVert (i + 1)) ↔ i % 2 = 1) ∧
    ∀ ⦃x y : V⦄, x ∈ F.verts → M.Adj x y → F.Adj x y

/-- **Outer and inner vertices of a matching forest.** For subgraphs $M,F$ and a vertex $v$ of $F$,
a parity occurs when some simple path in $F$ from a vertex outside $V(M)$ to $v$ has that length
parity. If $F$ is a matching forest, exactly one parity occurs: even for outer vertices and odd
for inner vertices.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§§4.1–4.3, pp. 454–455](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=6). -/
@[expose] def HasForestParity (F : G.Subgraph) (v : F.verts) (odd : Bool) : Prop :=
  ∃ (r : F.verts) (p : F.coe.Path r v), (r : V) ∉ M.verts ∧ p.val.length % 2 = odd.toNat

/-- **Unique parity in an alternating forest.** Each vertex of a matching forest is either
outer or inner, never both: its paths from a missed root have one well-defined length parity.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§§4.1–4.3, pp. 454–455](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=6),
for the outer and inner vertices of a planted tree. -/
theorem existsUnique_forestParity {F : G.Subgraph} (hF : IsMatchingForest M F) (v : F.verts) :
    ∃! odd : Bool, HasForestParity M F v odd := by
  obtain ⟨r, ⟨hr, hfree⟩, unique⟩ := hF.2.1 v
  obtain ⟨p, hp⟩ := hr.exists_isPath
  let P : F.coe.Path r v := ⟨p, hp⟩
  let odd := decide (p.length % 2 = 1)
  have parity : p.length % 2 = odd.toNat := by
    by_cases h : p.length % 2 = 1 <;> simp [odd, h]; omega
  refine ⟨odd, ⟨r, P, hfree, parity⟩, ?_⟩
  rintro b ⟨s, Q, hs, hb⟩
  obtain rfl := unique s ⟨Q.val.reachable, hs⟩
  obtain rfl : Q = P := (hF.1.subsingleton_path _ _).allEq _ _
  have hinj : Function.Injective Bool.toNat := by decide
  exact hinj (hb.symm.trans parity)

/-- **Blossom of a matching.** For a subgraph $M$ of a simple graph and a closed walk $B$, this
means that $B$ is a cycle and its length is $2r+1$, where $r$ is the number of cycle edges in
$M$. When $M$ is a matching, the starting vertex of the walk need not be the blossom base.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§4.5, p. 455](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=7). -/
@[expose] def IsMatchingBlossom {a : V} (B : G.Walk a a) : Prop :=
  B.IsCycle ∧ B.length = 2 * (M.edgeSet ∩ B.edgeSet).ncard + 1

/-- **Base of a blossom.** For a subgraph $M$ and a closed walk $B$, a vertex $b$ must occur on
$B$ and meet no edge belonging to both $M$ and $B$. In a blossom of a matching this vertex is
the base; it need not be missed by the ambient matching.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§4.5, p. 455](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=7). -/
@[expose] def IsBlossomBase {a : V} (B : G.Walk a a) (b : V) : Prop :=
  b ∈ B.toSubgraph.verts ∧ ¬ ∃ v, M.Adj b v ∧ B.toSubgraph.Adj b v

/-- **Flower with an alternating stem.** For a subgraph $M$, a closed walk $B$ and a path $P$
from $r$ to $b$, the blossom and base conditions hold for $B$ and $b$. The path is simple, starts
outside $V(M)$, has even length, and meets $B$ only at $b$. Its edges alternate starting outside
$M$, or it has length zero and $r=b$.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§§4.3 and 4.5, p. 455](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=7). -/
@[expose] def IsMatchingFlower {a r b : V} (B : G.Walk a a) (P : G.Walk r b) : Prop :=
  IsMatchingBlossom M B ∧ IsBlossomBase M B b ∧ r ∉ M.verts ∧ P.IsPath ∧ Even P.length ∧
    (∀ (i : ℕ) (_ : i < P.length), M.Adj (P.getVert i) (P.getVert (i + 1)) ↔ i % 2 = 1) ∧
    P.toSubgraph.verts ∩ B.toSubgraph.verts = {b}

-- Subgraph intersection retains isolated vertices. A matching here must instead consist
-- precisely of its edges and their ends.
private def supportedPart {W : Type*} {H : SimpleGraph W} (K : SimpleGraph W) (hle : K ≤ H) :
    H.Subgraph where
  verts := K.support
  Adj := K.Adj
  adj_sub := fun h ↦ hle h
  edge_vert := fun h ↦ ⟨_, h⟩
  symm := K.symm

/-- **Contracted matching of a blossom.** For a subgraph $M$ and any closed walk $B$, collapse
the visited vertices to one vertex. Retain the images of edges of $M$ whose endpoints do not
coalesce and include only their endpoints in the resulting subgraph. Parallel images are
identified. For a matching $M$ and a blossom $B$ of $M$ in a finite simple graph, the resulting
subgraph is a matching; the construction itself requires neither condition.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§§4.9–4.10, pp. 456–457](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=8),
for shrinking and the retained matching; here the contracted ambient graph is simple. -/
noncomputable def blossomContraction {a : V} (B : G.Walk a a) :
    (G.contractOutside B.toSubgraph.vertsᶜ).Subgraph :=
  supportedPart (M.spanningCoe.contractOutside B.toSubgraph.vertsᶜ)
    (map_monotone _ M.spanningCoe_le)

/-- **Uniqueness of the blossom base.** In a finite simple graph with a matching $M$, a cycle
of length $2r+1$ containing $r$ edges of $M$ has exactly one vertex not covered by those cycle
edges. This does not require a stem.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§4.5, p. 455](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=7). -/
theorem existsUnique_blossomBase [Finite V] (hm : M.IsMatching) {a : V} {B : G.Walk a a}
    (hB : IsMatchingBlossom M B) : ∃! b, IsBlossomBase M B b := by
  classical
  let C := B.toSubgraph
  let N := supportedPart (M.spanningCoe ⊓ C.spanningCoe) (inf_le_left.trans M.spanningCoe_le)
  have matchN : N.IsMatching := by
    intro x hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy, fun z hz ↦ hm.eq_of_adj_left hz.1 hy.1⟩
  have edges : N.edgeSet = M.edgeSet ∩ B.edgeSet := by
    ext ⟨x, y⟩; change (M.Adj x y ∧ C.Adj x y) ↔ _
    rw [← B.edgeSet_toSubgraph]; rfl
  have vertices : N.verts ⊆ C.verts := by rintro x ⟨y, hy⟩; exact C.edge_vert hy.2
  have size := GallaiEdmonds.matching_verts_ncard_eq G matchN
  have sizeC : C.verts.ncard = B.length := by
    let c := B.induce C.verts (fun _ hx ↦ B.mem_verts_toSubgraph.mpr hx)
    have hc : c.IsHamiltonianCycle := Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
      ⟨Walk.isCycle_induce.mpr hB.1, fun v ↦ by
        simpa [c] using B.mem_verts_toSubgraph.mp v.property⟩
    simpa only [c, Walk.length_induce, Nat.card_coe_set_eq] using
      (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq_natCard.mp hc).2.symm
  have diff := Set.ncard_sdiff_add_ncard_of_subset vertices
  rw [edges] at size
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp (show (C.verts \ N.verts).ncard = 1 by
    have := hB.2; omega)
  have iff (x : V) : IsBlossomBase M B x ↔ x = b := by
    change x ∈ C.verts \ N.verts ↔ _
    rw [hb]; rfl
  exact ⟨b, (iff b).mpr rfl, fun x hx ↦ (iff x).mp hx⟩

private theorem only_base [Finite V] (hm : M.IsMatching) {a : V} {B : G.Walk a a}
    (hB : IsMatchingBlossom M B) {b x y : V} (hb : IsBlossomBase M B b)
    (hx : x ∈ B.toSubgraph.verts) (hy : ¬ B.toSubgraph.Adj x y) (hxy : M.Adj x y) : x = b := by
  have hbase : IsBlossomBase M B x := ⟨hx, by
    rintro ⟨z, hz, hcycle⟩
    exact hy (hm.eq_of_adj_left hz hxy ▸ hcycle)⟩
  exact (existsUnique_blossomBase M hm hB).unique hbase hb

private theorem lift_inj {S : Set V} {b : V} (hb : b ∈ S) :
    Function.Injective (Option.elim' b (Subtype.val : ↥(Sᶜ : Set V) → V)) := by
  refine Option.injective_iff.mpr ⟨Subtype.val_injective, ?_⟩
  rintro ⟨x, hx⟩
  exact x.property ((show (x : V) = b from hx).symm ▸ hb)

/-- **Matching after shrinking a blossom.** In a finite simple graph, shrinking a blossom of a
matching gives a matching on the contracted graph. Outside vertices keep their original matching
adjacencies; an outside vertex is matched to the new vertex exactly when it was matched to the base.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§§4.9–4.10, pp. 456–457](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=8). -/
theorem blossomContraction_isMatching [Finite V] (hm : M.IsMatching) {a : V} {B : G.Walk a a}
    (hB : IsMatchingBlossom M B) {b : V} (hb : IsBlossomBase M B b) :
    (blossomContraction M B).IsMatching ∧
      (∀ x y : ↥(B.toSubgraph.vertsᶜ : Set V),
        (blossomContraction M B).Adj (some x) (some y) ↔ M.Adj x y) ∧
      (∀ x : ↥(B.toSubgraph.vertsᶜ : Set V),
        (blossomContraction M B).Adj (some x) none ↔ M.Adj x b) := by
  classical
  let N := blossomContraction M B
  let D := B.toSubgraph.vertsᶜ
  have kept (x y : D) : N.Adj (some x) (some y) ↔ M.Adj x y :=
    contractOutside_adj_some M.spanningCoe D x y
  have base (x : D) : N.Adj (some x) none ↔ M.Adj x b := by
    change (M.spanningCoe.contractOutside D).Adj (some x) none ↔ _
    rw [contractOutside_adj_none]
    constructor
    · rintro ⟨z, hz, hxz⟩
      have hin : z ∈ B.toSubgraph.verts := by simpa [D] using hz
      have eq := only_base M hm hB hb hin (fun h ↦ x.property h.snd_mem) hxz.symm
      exact eq ▸ hxz
    · intro hx; exact ⟨b, by simpa [D] using hb.1, hx⟩
  refine ⟨?_, kept, base⟩
  intro x hx
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, hy, ?_⟩
  intro z hz
  let lift : Option D → V := Option.elim' b Subtype.val
  have inj : Function.Injective lift := lift_inj hb.1
  apply inj
  have reflects {i j : Option D} (h : N.Adj i j) : M.Adj (lift i) (lift j) := by
    cases i <;> cases j
    · exact (N.adj_sub h).ne rfl |>.elim
    · exact ((base _).mp h.symm).symm
    · exact (base _).mp h
    · exact (kept _ _).mp h
  exact hm.eq_of_adj_left (reflects hz) (reflects hy)

/-- **Size of a matching after blossom contraction.** In a finite simple graph, shrinking a blossom
of length $2r+1$ reduces the number of edges in the matching by exactly $r$.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§§4.5 and 4.10, pp. 455 and 457](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=7),
for the cycle matching and the retained edges. -/
theorem blossomContraction_edge_count [Finite V] (hm : M.IsMatching) {a : V} {B : G.Walk a a}
    (hB : IsMatchingBlossom M B) :
    (blossomContraction M B).edgeSet.ncard + B.length / 2 = M.edgeSet.ncard := by
  classical
  obtain ⟨b, hb, _⟩ := existsUnique_blossomBase M hm hB
  let N := blossomContraction M B
  let D := B.toSubgraph.vertsᶜ
  let lift : Option D → V := Option.elim' b Subtype.val
  let f := collapseOutside D
  obtain ⟨_, kept, base⟩ := blossomContraction_isMatching M hm hB hb
  have back {x y : V} (hxy : M.Adj x y) (ho : ¬ B.toSubgraph.Adj x y) : lift (f x) = x := by
    by_cases hx : x ∈ D
    · simp [f, hx, lift]
    · have hin : x ∈ B.toSubgraph.verts := by simpa [D] using hx
      simpa [f, hx, lift] using (only_base M hm hB hb hin ho hxy).symm
  have image : Sym2.map lift '' N.edgeSet = M.edgeSet \ B.toSubgraph.edgeSet := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨x, y⟩, h, rfl⟩
      change N.Adj x y at h
      change M.Adj (lift x) (lift y) ∧ ¬ B.toSubgraph.Adj (lift x) (lift y)
      cases x with
      | none =>
        cases y with
        | none => exact ((N.adj_sub h).ne rfl).elim
        | some y => exact ⟨((base y).mp h.symm).symm, fun e ↦ y.property e.snd_mem⟩
      | some x =>
        refine ⟨?_, fun e ↦ x.property e.fst_mem⟩
        cases y with
        | none => exact (base x).mp h
        | some y => exact (kept x y).mp h
    · rintro ⟨x, y⟩ ⟨hmxy, hnxy⟩
      change M.Adj x y at hmxy
      change ¬ B.toSubgraph.Adj x y at hnxy
      have hx := back hmxy hnxy
      have hy := back hmxy.symm (fun h ↦ hnxy h.symm)
      refine ⟨s(f x, f y), ?_, ?_⟩
      · change (M.spanningCoe.map f).Adj (f x) (f y)
        exact ⟨fun e ↦ (M.adj_sub hmxy).ne (hx.symm.trans ((congrArg lift e).trans hy)),
          x, y, hmxy, rfl, rfl⟩
      · simp [hx, hy]
  rw [B.edgeSet_toSubgraph] at image
  have inj : Function.Injective lift := lift_inj hb.1
  have card := Set.ncard_image_of_injective N.edgeSet (Sym2.map.injective inj)
  rw [image] at card
  have partition := Set.ncard_inter_add_ncard_sdiff_eq_ncard M.edgeSet B.edgeSet
  have len := hB.2
  change N.edgeSet.ncard + B.length / 2 = M.edgeSet.ncard
  omega

end MathlibExt.Combinatorics.Matching
