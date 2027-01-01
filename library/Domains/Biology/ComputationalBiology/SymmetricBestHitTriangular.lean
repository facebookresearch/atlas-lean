/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SymmetricBestHits
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity

/-!
# Counting edges in clusters of orthologous groups

We use the symmetric best-hit graph, triangle-path and COG definitions of the imported modules.
In a triangle-path, successive triangles share exactly one edge and nonconsecutive triangles
share none. For a nonempty finite walk of triangles of a simple graph with an edge shared at
each step, the shortening argument for `SimpleGraph.Subgraph.IsTriangularlyConnected.sup` gives
a triangle-path with the same endpoint triangles; the original walk need not be a path.
In a finite simple graph, the summed edge count of all COGs counts exactly the edges on triangles.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
1481–1487, §2.1, doi:10.1093/bioinformatics/btq229.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

open SimpleGraph Domains.Biology.ComputationalBiology.SymmetricBestHits

namespace Domains.Biology.ComputationalBiology.SymmetricBestHitTriangular

variable {V : Type*} {G : SimpleGraph V}

private theorem mem_edgeSet_of_isEdgeOn {H : SimpleGraph V} {t : Finset V} {e : Sym2 V}
    (ht : H.IsNClique 3 t) (he : IsEdgeOn t e) : e ∈ H.edgeSet := by
  induction e using Sym2.ind with
  | h a b =>
    obtain ⟨hab, ha, hb⟩ := isEdgeOn_mk.mp he
    exact ht.isClique ha hb hab

private theorem nontrivial_edges_of_triangle {C : G.Subgraph} {t : Finset V}
    (ht : C.spanningCoe.IsNClique 3 t) : C.edgeSet.Nontrivial := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  exact ⟨s(a, b), Subgraph.mem_edgeSet.mpr (ht.isClique (by simp) (by simp) hab),
    s(a, c), Subgraph.mem_edgeSet.mpr (ht.isClique (by simp) (by simp) hac),
    fun h => hbc (Sym2.congr_right.mp h)⟩

private theorem triangle_through_edge {C : G.Subgraph} (hC : C.IsTriangularlyConnected)
    (hE : C.edgeSet.Nontrivial) {e : Sym2 V} (he : e ∈ C.edgeSet) :
    ∃ t, C.spanningCoe.IsNClique 3 t ∧ IsEdgeOn t e := by
  obtain ⟨a, ha, b, hb, hab⟩ := hE
  obtain ⟨f, hf, hef⟩ : ∃ f ∈ C.edgeSet, e ≠ f := by
    by_cases h : e = a
    · exact ⟨b, hb, h ▸ hab⟩
    · exact ⟨a, ha, h⟩
  obtain ⟨k, P, hP, hfirst, _⟩ := hC.2 e he f hf hef
  exact ⟨P 0, hP.isNClique 0, hfirst⟩

/-- A subgraph of a simple graph is a COG exactly when it is maximal among the triangularly
connected subgraphs and has two distinct edges (Kristensen et al., §2.1, triangle seed). -/
theorem isCOG_iff_maximal_and_two_edges (C : G.Subgraph) :
    IsCOG G C ↔ Maximal Subgraph.IsTriangularlyConnected C ∧ C.edgeSet.Nontrivial := by
  constructor
  · rintro ⟨hm, t, ht⟩
    exact ⟨hm, nontrivial_edges_of_triangle ht⟩
  · rintro ⟨hm, hE⟩
    obtain ⟨e, he⟩ := hE.nonempty
    obtain ⟨t, ht, _⟩ := triangle_through_edge hm.1 hE he
    exact ⟨hm, t, ht⟩

private theorem triangle_of_cog_edge {C : G.Subgraph} (hC : IsCOG G C) {e : Sym2 V}
    (he : e ∈ C.edgeSet) : ∃ t, G.IsNClique 3 t ∧ IsEdgeOn t e := by
  obtain ⟨hm, hE⟩ := (isCOG_iff_maximal_and_two_edges C).mp hC
  obtain ⟨t, ht, het⟩ := triangle_through_edge hm.1 hE he
  exact ⟨t, ht.mono (Subgraph.spanningCoe_le C), het⟩

/-- For any unordered pair of vertices of a finite simple graph, exactly one COG contains that
edge if and only if the pair is an edge on some triangle of the graph (Kristensen et al., §2.1). -/
theorem existsUnique_cog_edge_iff [Finite V] (e : Sym2 V) :
    (∃! C : G.Subgraph, IsCOG G C ∧ e ∈ C.edgeSet) ↔
      ∃ t, G.IsNClique 3 t ∧ IsEdgeOn t e := by
  constructor
  · rintro ⟨C, ⟨hC, he⟩, _⟩
    exact triangle_of_cog_edge hC he
  · rintro ⟨t, ht, he⟩
    obtain ⟨C, ⟨hC, htC⟩, _⟩ := existsUnique_isCOG_of_isNClique ht
    have heC : e ∈ C.edgeSet := mem_edgeSet_of_isEdgeOn htC he
    refine ⟨C, ⟨hC, heC⟩, fun D ⟨hD, heD⟩ => ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp
      (Subgraph.disjoint_edgeSet_of_maximal_isTriangularlyConnected hD.1 hC.1 hne) heD heC

/-- The finite set of all clusters of orthologous groups of a finite simple graph, with a COG
counted once regardless of how many triangles it contains (Kristensen et al., §2.1). -/
noncomputable def cogs [Finite V] (G : SimpleGraph V) : Finset G.Subgraph :=
  Set.Finite.toFinset (s := {C | IsCOG G C}) (by
    classical
    let _ := Fintype.ofFinite V
    let owner (t : {t : Finset V // G.IsNClique 3 t}) :=
      (existsUnique_isCOG_of_isNClique t.2).exists.choose
    refine (Set.finite_range owner).subset ?_
    intro C hC
    obtain ⟨t, ht⟩ := hC.2
    let u : {t : Finset V // G.IsNClique 3 t} := ⟨t, ht.mono (Subgraph.spanningCoe_le C)⟩
    exact ⟨u, (existsUnique_isCOG_of_isNClique u.2).unique
      (existsUnique_isCOG_of_isNClique u.2).exists.choose_spec ⟨hC, ht⟩⟩)

/-- For a subgraph `C` of a finite simple graph, `C` belongs to `cogs G` exactly when it is a
COG of `G` (Kristensen et al., §2.1). -/
@[simp] theorem mem_cogs [Finite V] {C : G.Subgraph} : C ∈ cogs G ↔ IsCOG G C :=
  Set.Finite.mem_toFinset _

/-- In a finite simple graph, the sum of the edge counts of all COGs is the number of unordered
pairs lying on triangles of the graph (edge-disjointness of Kristensen et al., §2.1). -/
theorem sum_cog_edges_eq [Finite V] (G : SimpleGraph V) :
    ∑ C ∈ cogs G, C.edgeSet.ncard = {e : Sym2 V | ∃ t, G.IsNClique 3 t ∧ IsEdgeOn t e}.ncard := by
  classical
  let E (C : G.Subgraph) := C.edgeSet.toFinite.toFinset
  let A : Set (Sym2 V) := {e | ∃ t, G.IsNClique 3 t ∧ IsEdgeOn t e}
  have card (C : G.Subgraph) : C.edgeSet.ncard = (E C).card := by
    change C.edgeSet.ncard = C.edgeSet.toFinite.toFinset.card
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have disj : (cogs G : Set G.Subgraph).PairwiseDisjoint E := by
    intro C hC D hD hne
    have h := Subgraph.disjoint_edgeSet_of_maximal_isTriangularlyConnected
      (mem_cogs.mp hC).1 (mem_cogs.mp hD).1 hne
    exact Finset.disjoint_left.mpr fun e he he' => Set.disjoint_left.mp h
      (C.edgeSet.toFinite.mem_toFinset.mp he) (D.edgeSet.toFinite.mem_toFinset.mp he')
  have union_eq : ↑((cogs G).biUnion E) = A := by
    ext e
    simp only [Finset.mem_coe, Finset.mem_biUnion, E, Set.Finite.mem_toFinset, mem_cogs]
    constructor
    · rintro ⟨C, hC, he⟩
      exact triangle_of_cog_edge hC he
    · intro he
      obtain ⟨C, ⟨hC, heC⟩, _⟩ := (existsUnique_cog_edge_iff (G := G) e).mpr he
      exact ⟨C, hC, heC⟩
  calc ∑ C ∈ cogs G, C.edgeSet.ncard = ∑ C ∈ cogs G, (E C).card :=
          Finset.sum_congr rfl fun C _ => card C
    _ = ((cogs G).biUnion E).card := (Finset.card_biUnion disj).symm
    _ = A.ncard := by rw [← union_eq, Set.ncard_coe_finset]

/-- In a finite simple graph, the total number of edges counted across all COGs does not exceed
the number of graph edges (Kristensen et al., §2.1, edge-disjointness). -/
theorem sum_cog_edges_le [Finite V] (G : SimpleGraph V) :
    ∑ C ∈ cogs G, C.edgeSet.ncard ≤ G.edgeSet.ncard := by
  rw [sum_cog_edges_eq]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro e ⟨t, ht, he⟩
  exact mem_edgeSet_of_isEdgeOn ht he

/-- For finite gene and genome types with decidable equality, a genome assignment with at most
`p` genes per genome, and linearly ordered scores, the symmetric best-hit graph is genome-colorable,
has at most `g*p` vertices, `choose g 2 * p²` edges and `choose g 3 * p³` triangles, and the total
edge count of its COGs is at most its edge count, where `g` is the number of genomes
(Kristensen et al., §2.1). -/
theorem symBet_counts {ι α : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    [LinearOrder α] (genome : V → ι) (s : V → V → α) {p : ℕ}
    (hp : ∀ i, (Finset.univ.filter fun v => genome v = i).card ≤ p) :
    let H := symBetGraph genome s
    let g := Fintype.card ι
    H.Colorable g ∧ Fintype.card V ≤ g * p ∧
      (∑ C ∈ cogs H, C.edgeSet.ncard) ≤ H.edgeFinset.card ∧
      H.edgeFinset.card ≤ g.choose 2 * p ^ 2 ∧ (H.cliqueFinset 3).card ≤ g.choose 3 * p ^ 3 := by
  refine ⟨colorable_symBetGraph genome s, card_le_card_mul genome hp, ?_,
    card_edgeFinset_symBetGraph_le genome s hp, card_cliqueFinset_three_symBetGraph_le genome s hp⟩
  exact (sum_cog_edges_le (symBetGraph genome s)).trans_eq (Set.ncard_eq_toFinset_card' _)

/-- For fixed natural `p` and `k`, if a natural count `f g` is at most `choose g k * p^k` for
all natural `g`, its real-valued growth is `O(g^k)` as `g` tends to infinity (Kristensen et al.,
§2.1, for the edge and triangle counts at `k=2,3`). -/
theorem isBigO_of_le_genome_bound (f : ℕ → ℕ) (p k : ℕ)
    (hf : ∀ g, f g ≤ g.choose k * p ^ k) :
    (fun g : ℕ => (f g : ℝ)) =O[Filter.atTop] (fun g : ℕ => (g : ℝ) ^ k) := by
  apply Asymptotics.IsBigO.of_bound ((p : ℝ) ^ k)
  filter_upwards with g
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have h := (hf g).trans (Nat.mul_le_mul_right (p ^ k) (Nat.choose_le_pow g k))
  rw [Nat.mul_comm] at h
  exact_mod_cast h

/-- **Symmetric best-hit graphs and their clusters of orthologous groups.** Let `V` be a finite
type of genes assigned to the genomes of a finite type `ι` by `genome : V → ι`, let `s : V → V → α`
score genes against each other in a linear order `α`, let `p` bound the number of genes of each
genome (`(Finset.univ.filter fun v => genome v = i).card ≤ p` for every genome `i`), let
`g = Fintype.card ι` be the number of genomes, and let `H = symBetGraph genome s` be the
symmetric best-hit graph. Then:

* `H` has a proper coloring with `g` colors, so it is `g`-partite;
* `H` has at most `g * p` vertices, at most `g.choose 2 * p ^ 2` edges and at most
  `g.choose 3 * p ^ 3` triangles (`3`-cliques), and for fixed `p` these bounds are `O(g ^ 2)` and
  `O(g ^ 3)` as `g` tends to infinity;
* two distinct subgraphs of `H` that are each maximal among the triangularly connected subgraphs
  of `H` have no edge in common and no triangle in common;
* every triangle `t` of `H` is a triangle of exactly one COG of `H` (`IsCOG`), that is, of exactly
  one subgraph that is maximal among the triangularly connected subgraphs and contains a
  triangle.

Ties between best matches are not broken, which is why the edge and triangle bounds carry `p ^ 2`
and `p ^ 3`.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (the `g`-partite graph with `n ≤ gp`, the quadratic and cubic growth of the numbers of
edges and triangles, the edge-disjointness of COGs, and the proof of the theorem on EdgeSearch,
Statement 2). The source's explicit bounds `C(g, 2) p` and `C(g, 3) p` are not derived here. -/
theorem symBet_cogs_and_counts {ι α : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] [LinearOrder α] (genome : V → ι) (s : V → V → α) {p : ℕ}
    (hp : ∀ i, (Finset.univ.filter fun v => genome v = i).card ≤ p) :
    let H := symBetGraph genome s
    let g := Fintype.card ι
    H.Colorable g ∧ Fintype.card V ≤ g * p ∧
      H.edgeFinset.card ≤ g.choose 2 * p ^ 2 ∧ (H.cliqueFinset 3).card ≤ g.choose 3 * p ^ 3 ∧
      ((fun n : ℕ => ((n.choose 2 * p ^ 2 : ℕ) : ℝ)) =O[Filter.atTop] fun n : ℕ => (n : ℝ) ^ 2) ∧
      ((fun n : ℕ => ((n.choose 3 * p ^ 3 : ℕ) : ℝ)) =O[Filter.atTop] fun n : ℕ => (n : ℝ) ^ 3) ∧
      (∀ C D : H.Subgraph, Maximal Subgraph.IsTriangularlyConnected C →
        Maximal Subgraph.IsTriangularlyConnected D → C ≠ D →
          Disjoint C.edgeSet D.edgeSet ∧
            ∀ t, C.spanningCoe.IsNClique 3 t → ¬ D.spanningCoe.IsNClique 3 t) ∧
      ∀ t, H.IsNClique 3 t → ∃! C : H.Subgraph, IsCOG H C ∧ C.spanningCoe.IsNClique 3 t :=
  ⟨colorable_symBetGraph genome s, card_le_card_mul genome hp,
    card_edgeFinset_symBetGraph_le genome s hp, card_cliqueFinset_three_symBetGraph_le genome s hp,
    isBigO_of_le_genome_bound (fun n => n.choose 2 * p ^ 2) p 2 fun _ => le_rfl,
    isBigO_of_le_genome_bound (fun n => n.choose 3 * p ^ 3) p 3 fun _ => le_rfl,
    fun _ _ hC hD hne => ⟨Subgraph.disjoint_edgeSet_of_maximal_isTriangularlyConnected hC hD hne,
      fun _ ht => Subgraph.not_isNClique_of_maximal_isTriangularlyConnected hC hD hne ht⟩,
    fun _ ht => existsUnique_isCOG_of_isNClique ht⟩

end Domains.Biology.ComputationalBiology.SymmetricBestHitTriangular
