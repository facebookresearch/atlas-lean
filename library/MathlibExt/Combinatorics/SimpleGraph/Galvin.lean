/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.KernelListColoring
public import MathlibExt.GraphTheory.ChromaticIndex
public import MathlibExt.GraphTheory.ListChromaticIndex
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import all MathlibExt.Combinatorics.SimpleGraph.KernelListColoring
import MathlibExt.Combinatorics.SimpleGraph.EdgeColoring

/-!
# Galvin's list edge coloring theorem

König's theorem supplies an ordinary edge coloring. On each side of a bipartition, direct
incidences according to the colors, using opposite orders on the two sides. Parallel edges
therefore give both directions, not a single orientation of the simple line graph. We apply
the kernel lemma in its arc-cover form, which permits these opposite directions.

To find a kernel on a set of edges, retain the favorite edge at each left endpoint. If two
favorites conflict on the right, discard the one less preferred there and recurse. The winning
favorite has no better alternative on its left, so a kernel of the reduced set absorbs the
discarded edge as well. This argument ranks the edges themselves, including parallel copies.
-/

namespace SimpleGraph.EdgeIndexedMultigraph

open Finset Digraph.SecondNeighborhood
open MathlibExt.GraphTheory.ChromaticIndexWanted (chromaticIndex chromaticIndex_spec)
open MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted (multigraph_bounded_color)

variable {V E A B : Type*} {k : ℕ}

-- Endpoint presentation of the preference relation used in the induction.
private def preference (l : E → A) (r : E → B) (c : E → Fin k) : Digraph E where
  Adj e f := (l e = l f ∧ c f < c e) ∨ (r e = r f ∧ c e < c f)

variable {l : E → A} {r : E → B} {c : E → Fin k}

-- A favorite minimizes its color among the available edges at its left endpoint.
private lemma kernel_finset (S : Finset E) :
    ∃ K, (preference l r c).IsKernelOn (S : Set E) K := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let P : Set E := {e | e ∈ S ∧ ∀ f ∈ S, l e = l f → c e ≤ c f}
    by_cases hi : ∀ e ∈ P, ∀ f ∈ P, ¬ (preference l r c).Adj e f
    · refine ⟨P, fun _ he => he.1, hi, fun e he hp => ?_⟩
      let T := S.filter (fun f => l e = l f)
      obtain ⟨f, hf, hmin⟩ := exists_min_image T c ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
      obtain ⟨hfs, hlf⟩ := mem_filter.mp hf
      have hfp : f ∈ P := ⟨hfs, fun g hg hlg => hmin g (mem_filter.mpr ⟨hg, hlf.trans hlg⟩)⟩
      refine ⟨f, hfp, Or.inl ⟨hlf, lt_of_not_ge ?_⟩⟩
      exact fun hef => hp ⟨he, fun g hg hlg => hef.trans (hmin g (mem_filter.mpr ⟨hg, hlg⟩))⟩
    · push Not at hi
      obtain ⟨e, he, f, hf, harc⟩ := hi
      rcases harc with ⟨hl, hlt⟩ | ⟨hr, hlt⟩
      · exact (not_lt_of_ge (he.2 f hf.1 hl) hlt).elim
      · obtain ⟨K, hsub, hind, habs⟩ := ih (S.erase e) (erase_ssubset he.1)
        refine ⟨K, fun g hg => mem_of_mem_erase (hsub hg), hind, fun g hg hgK => ?_⟩
        by_cases hge : g = e
        · subst g
          by_cases hfk : f ∈ K
          · exact ⟨f, hfk, Or.inr ⟨hr, hlt⟩⟩
          · have hfe : f ≠ e := fun h => hlt.ne (congrArg c h.symm)
            obtain ⟨w, hw, hlw | hrw⟩ := habs f (mem_erase.mpr ⟨hfe, hf.1⟩) hfk
            · exact (not_lt_of_ge (hf.2 w (mem_of_mem_erase (hsub hw)) hlw.1) hlw.2).elim
            · exact ⟨w, hw, Or.inr ⟨hr.trans hrw.1, hlt.trans hrw.2⟩⟩
        · exact habs g (mem_erase.mpr ⟨hge, hg⟩) hgK

private lemma preference_outDegree_lt
    (hl : ∀ e f, l e = l f → c e = c f → e = f) (hr : ∀ e f, r e = r f → c e = c f → e = f)
    (e : E) : outDegree (preference l r c) e < k := by
  let N := outNeighborhood (preference l r c) e
  have hinj : Set.InjOn c N := by
    intro f hf g hg heq
    rcases hf with hf | hf <;> rcases hg with hg | hg
    · exact hl _ _ (hf.1.symm.trans hg.1) heq
    · exact ((hf.2.trans hg.2).ne heq).elim
    · exact ((hg.2.trans hf.2).ne heq.symm).elim
    · exact hr _ _ (hf.1.symm.trans hg.1) heq
  have hnot : c e ∉ c '' N := by
    rintro ⟨f, h | h, he⟩ <;> exact h.2.ne (by first | exact he | exact he.symm)
  change N.ncard < k
  rw [← hinj.ncard_image]
  simpa using Set.ncard_lt_card (s := c '' N) (fun h => hnot (h ▸ Set.mem_univ _))

variable (M : EdgeIndexedMultigraph V E)

-- Choose an ordered pair of ends for each edge, using the given bipartition. The disjointness
-- of the two parts excludes cross-identifications when detecting a shared endpoint.
private lemma bipartite_ends {s t : Set V} (hst : M.underlying.IsBipartiteWith s t) :
    ∃ l r : E → V, (∀ e, l e ∈ s ∧ r e ∈ t) ∧ ∀ v e, M.Inc v e ↔ v = l e ∨ v = r e := by
  have ends (e : E) : ∃ a ∈ s, ∃ b ∈ t, M.ends e = s(a, b) := by
    induction h : M.ends e using Sym2.inductionOn with
    | _ a b =>
      rcases hst.mem_of_adj (M.underlying_adj.mpr ⟨e, h⟩) with h' | h'
      · exact ⟨a, h'.1, b, h'.2, rfl⟩
      · exact ⟨b, h'.2, a, h'.1, Sym2.eq_swap⟩
  choose l hl r hr he using ends
  exact ⟨l, r, fun e => ⟨hl e, hr e⟩, fun v e => by rw [inc_iff, he, Sym2.mem_iff]⟩

/-- **Galvin's digraph on bipartite edges.** Given a proper edge coloring $c$, direct a shared
incidence in the first part toward the edge of larger color, and a shared incidence in the
second part toward the edge of smaller color. The vertices of the digraph are the edge identities.

Sources:
- Reinhard Diestel, *Graph Theory*, 6th ed.,
  [proof of Theorem 5.4.4, p. 138](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=16),
  uses opposite colour orders on the two sides for simple graphs (with the parts interchanged).
- O. V. Borodin, A. V. Kostochka and D. R. Woodall, *On kernel-perfect orientations of line
  graphs*, Discrete Math. 191 (1998), [§1, pp. 45–46](https://kostochk.web.illinois.edu/docs/2000/dm1998BorWoo.pdf#page=1),
  use two line edges for a pair of edges sharing both ends. The definition here records
  adjacency whenever either shared incidence gives the indicated direction.
- Jessica McDonald, *On Galvin orientations of line graphs and list-edge-colouring*,
  §2, p. 3. -/
@[expose] public def galvinDigraph (s t : Set V) (c : M.lineGraph.Coloring (Fin k)) :
    Digraph E where
  Adj e f := ∃ v, M.Inc v e ∧ M.Inc v f ∧ ((v ∈ s ∧ c e < c f) ∨ (v ∈ t ∧ c f < c e))

private lemma preference_eq {s t : Set V} (hst : M.underlying.IsBipartiteWith s t)
    {l r : E → V} (hs : ∀ e, l e ∈ s ∧ r e ∈ t) (hi : ∀ v e, M.Inc v e ↔ v = l e ∨ v = r e)
    (c : M.lineGraph.Coloring (Fin k)) : M.galvinDigraph s t c = preference r l c := by
  ext e f
  change (∃ v, M.Inc v e ∧ M.Inc v f ∧ _) ↔ _
  constructor
  · rintro ⟨v, he, hf, h | h⟩
    · have left (g : E) (hg : M.Inc v g) : v = l g := ((hi v g).mp hg).resolve_right
        (fun eq => Set.disjoint_left.mp hst.disjoint h.1 (eq ▸ (hs g).2))
      exact Or.inr ⟨(left e he).symm.trans (left f hf), h.2⟩
    · have right (g : E) (hg : M.Inc v g) : v = r g := ((hi v g).mp hg).resolve_left
        (fun eq => Set.disjoint_left.mp hst.disjoint (eq ▸ (hs g).1) h.1)
      exact Or.inl ⟨(right e he).symm.trans (right f hf), h.2⟩
  · rintro (⟨h, hlt⟩ | ⟨h, hlt⟩)
    · exact ⟨r e, (hi _ _).mpr (Or.inr rfl), (hi _ _).mpr (Or.inr h), Or.inr ⟨(hs e).2, hlt⟩⟩
    · exact ⟨l e, (hi _ _).mpr (Or.inl rfl), (hi _ _).mpr (Or.inl h), Or.inl ⟨(hs e).1, hlt⟩⟩

/-- **Kernel-perfectness of Galvin's bipartite orientation.** For every proper edge coloring
of a finite bipartite multigraph, the resulting Galvin digraph has a kernel on each edge subset.

Sources:
- Reinhard Diestel, *Graph Theory*, 6th ed.,
  [proof of Theorem 5.4.4, pp. 138–139](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=16),
  obtains kernels from stable matchings for a simple bipartite graph with an optimal edge
  colouring. Kernel-perfectness for edge-indexed multigraphs and any proper $k$-edge
  colouring is proved here.
- Jessica McDonald, *On Galvin orientations of line graphs and list-edge-colouring*,
  §2, p. 3. -/
public theorem galvinDigraph_kernelPerfect [Finite E] {s t : Set V}
    (hst : M.underlying.IsBipartiteWith s t) (c : M.lineGraph.Coloring (Fin k)) :
    (M.galvinDigraph s t c).IsKernelPerfect := by
  classical
  obtain ⟨l, r, hs, hi⟩ := M.bipartite_ends hst
  rw [M.preference_eq hst hs hi c]
  intro S
  simpa using kernel_finset (l := r) (r := l) (c := ⇑c) S.toFinite.toFinset

/-- **Outdegree bound for Galvin's bipartite orientation.** Given a proper coloring of the edges
with $k$ colors, every edge has fewer than $k$ out-neighbors in the Galvin digraph.

Sources:
- Reinhard Diestel, *Graph Theory*, 6th ed.,
  [proof of Theorem 5.4.4, p. 138](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=16),
  counts out-neighbours at the two ends in a simple bipartite graph with an optimal edge
  colouring. The bound for an arbitrary proper $k$-edge colouring of the multigraph
  is proved here.
- Jessica McDonald, *On Galvin orientations of line graphs and list-edge-colouring*,
  §2, p. 3. -/
public theorem galvinDigraph_outDegree_lt {s t : Set V}
    (hst : M.underlying.IsBipartiteWith s t) (c : M.lineGraph.Coloring (Fin k)) (e : E) :
    outDegree (M.galvinDigraph s t c) e < k := by
  obtain ⟨l, r, hs, hi⟩ := M.bipartite_ends hst
  rw [M.preference_eq hst hs hi c]
  have inj (v : V) {e f : E} (he : M.Inc v e) (hf : M.Inc v f) (hc : c e = c f) : e = f := by
    by_contra h
    exact c.valid (M.lineGraph_adj.mpr ⟨h, v, he, hf⟩) hc
  exact preference_outDegree_lt (fun e f h => inj (r e) ((hi _ _).mpr (Or.inr rfl))
    ((hi _ _).mpr (Or.inr h))) (fun e f h => inj (l e) ((hi _ _).mpr (Or.inl rfl))
    ((hi _ _).mpr (Or.inl h))) e

/-- **Ordinary edge coloring from list edge coloring.** If the edges of a finite loopless
multigraph can be properly colored from every assignment of lists of size at least $k$, its
chromatic index is at most $k$.

Sources:
- Reinhard Diestel, *Graph Theory*, 6th ed.,
  [§5.4, p. 134](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=12),
  compares list and ordinary colourings by taking identical lists. The edge-indexed
  multigraph formulation is proved here.
- Jessica McDonald, *On Galvin orientations of line graphs and list-edge-colouring*,
  §1, p. 1. -/
public theorem chromaticIndex_le_of_isListColorable [Finite E]
    (h : M.lineGraph.IsListColorable k) : chromaticIndex M ≤ k := by
  obtain ⟨c⟩ := h.colorable
  exact ((chromaticIndex_spec M).1 k).mpr ⟨c, fun _ _ he hv =>
    c.valid (M.lineGraph_adj.mpr ⟨he, hv⟩)⟩

private lemma maxDegree_le_chromaticIndex [Fintype V] [Finite E] :
    M.maxDegree ≤ chromaticIndex M := by
  obtain ⟨c, hc⟩ := ((chromaticIndex_spec M).1 _).mp le_rfl
  apply Finset.sup_le
  intro v _
  have h : Set.InjOn c {e | M.Inc v e} := by
    intro e he f hf hcol
    by_contra hne
    exact hc e f hne ⟨v, he, hf⟩ hcol
  rw [M.degree_eq_ncard_inc, ← h.ncard_image]
  simpa using Set.ncard_le_card (c '' {e | M.Inc v e})

-- The arc-cover kernel lemma uses the existence, not the uniqueness, of a direction on each
-- adjacency. This matters when two different edges have both of their ends in common.
private lemma listColorable_of_cover [Finite E] {D : Digraph E}
    (cover : ∀ ⦃e f⦄, M.lineGraph.Adj e f → D.Adj e f ∨ D.Adj f e)
    (hk : D.IsKernelPerfect) (hd : ∀ e, outDegree D e < k) : M.lineGraph.IsListColorable k :=
  fun _ _ L hL => color_from_finsets cover hk L (fun e => (hd e).trans_le (hL e))

/-- **Kernel lemma for list edge coloring.** Orient each edge of the line multigraph of a finite
loopless multigraph $M$: for distinct incident edges $e,f$ of $M$, choose one direction at each
common endpoint $v$. Write $P(e,f,v)$ for the choice $e\to f$ there. If this orientation is
kernel-perfect and each edge sends out fewer than $k$ arcs, $M$ is $k$-list-edge-colorable.

Sources:
- Ian Gossett, *A Note on Kernel-Perfect Orientations and DP-Colorings from Derangement
  Assignments*, [§2.1, Definition 2 and Theorem 4, p. 2](https://arxiv.org/pdf/2407.10007v1#page=2),
  states the Bondy–Boppana–Siegel list-colouring lemma for kernel-perfect biorientations,
  with list sizes greater than the outdegrees. The reduction from the separate directed
  incidences of a line multigraph to that out-neighbour bound is proved here.
- Jessica McDonald, *On Galvin orientations of line graphs and list-edge-colouring*,
  §1, Lemma 1, p. 2. -/
public theorem isListColorable_of_kernelPerfect [Finite V] [Finite E] (P : E → E → V → Prop)
    (hor : ∀ e f v, P e f v ↔ e ≠ f ∧ M.Inc v e ∧ M.Inc v f ∧ ¬ P f e v)
    (hk : (⟨fun e f => ∃ v, P e f v⟩ : Digraph E).IsKernelPerfect)
    (hd : ∀ e, {p : E × V | P e p.1 p.2}.ncard < k) : M.lineGraph.IsListColorable k := by
  classical
  apply M.listColorable_of_cover (D := ⟨fun e f => ∃ v, P e f v⟩) _ hk
  · intro e
    let out := {p : E × V | P e p.1 p.2}
    have he : outNeighborhood (⟨fun e f => ∃ v, P e f v⟩ : Digraph E) e = Prod.fst '' out := by
      ext f
      exact ⟨fun ⟨v, hv⟩ => ⟨(f, v), hv, rfl⟩, fun ⟨⟨_, v⟩, hv, rfl⟩ => ⟨v, hv⟩⟩
    rw [outDegree, he]
    exact (Set.ncard_image_le (s := out) (f := Prod.fst)).trans_lt (hd e)
  · intro e f hadj
    obtain ⟨hne, v, hev, hfv⟩ := M.lineGraph_adj.mp hadj
    by_cases h : P e f v
    · exact Or.inl ⟨v, h⟩
    · exact Or.inr ⟨v, (hor f e v).mpr ⟨hne.symm, hfv, hev, h⟩⟩

private lemma listColorable_maxDegree [Fintype V] [Finite E] (hb : M.underlying.IsBipartite) :
    M.lineGraph.IsListColorable M.maxDegree := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨s, t, hst⟩ := hb.exists_isBipartiteWith
  obtain ⟨l, r, hs, hi⟩ := M.bipartite_ends hst
  have bound (p : E → V) (hp : ∀ e, M.Inc (p e) e) (v : V) :
      (univ.filter (fun e => p e = v)).card ≤ M.maxDegree := by
    refine le_trans (card_le_card (t := univ.filter (M.Inc v)) ?_) ?_
    · intro e he
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2 ▸ hp e⟩
    · rw [M.filter_inc_card]; exact Finset.le_sup (f := M.degree) (Finset.mem_univ v)
  obtain ⟨c, hl, hr⟩ := multigraph_bounded_color M.maxDegree V V E l r
    (bound l (fun e => (hi _ e).mpr (Or.inl rfl))) (bound r (fun e => (hi _ e).mpr (Or.inr rfl)))
  have lr (e f : E) : l e ≠ r f := fun h =>
    Set.disjoint_left.mp hst.disjoint (hs e).1 (h ▸ (hs f).2)
  let col := Coloring.mk (G := M.lineGraph) c (fun {e f} h hcol => by
    obtain ⟨hne, v, he, hf⟩ := M.lineGraph_adj.mp h
    rcases (hi _ _).mp he with rfl | rfl <;> rcases (hi _ _).mp hf with h | h
    · exact hne (hl _ _ h hcol)
    · exact lr _ _ h
    · exact lr _ _ h.symm
    · exact hne (hr _ _ h hcol))
  let D := M.galvinDigraph s t col
  have cover {e f} (h : M.lineGraph.Adj e f) : D.Adj e f ∨ D.Adj f e := by
    obtain ⟨_, v, he, hf⟩ := M.lineGraph_adj.mp h
    have hv : v ∈ s ∨ v ∈ t := ((hi _ _).mp he).elim
      (fun eq => Or.inl (eq ▸ (hs e).1)) (fun eq => Or.inr (eq ▸ (hs e).2))
    rcases hv with hvs | hvt <;> rcases lt_or_gt_of_ne (col.valid h) with hlt | hlt
    · exact Or.inl ⟨v, he, hf, Or.inl ⟨hvs, hlt⟩⟩
    · exact Or.inr ⟨v, hf, he, Or.inl ⟨hvs, hlt⟩⟩
    · exact Or.inr ⟨v, hf, he, Or.inr ⟨hvt, hlt⟩⟩
    · exact Or.inl ⟨v, he, hf, Or.inr ⟨hvt, hlt⟩⟩
  exact M.listColorable_of_cover (D := D) (fun {_ _} => cover)
    (M.galvinDigraph_kernelPerfect hst col) (M.galvinDigraph_outDegree_lt hst col)

/-- **Galvin's list edge coloring theorem.** In a finite bipartite loopless multigraph $M$,
the list chromatic index and the ordinary chromatic index are both $\Delta(M)$. Parallel edges
are distinct edges and may have different lists of colors.

Sources:
- Fred Galvin, *The List Chromatic Index of a Bipartite Multigraph*,
  [abstract, p. 153](https://www.sciencedirect.com/science/article/pii/S0095895685710118),
  states the equality of both indices and the maximum degree for bipartite multigraphs.
- Reinhard Diestel, *Graph Theory*, 6th ed.,
  [Theorem 5.4.4 and Corollary 5.4.5, pp. 138–139](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=16),
  for simple graphs.
- Jessica McDonald, *On Galvin orientations of line graphs and list-edge-colouring*,
  §1, pp. 1–2 and §2, p. 3. -/
public theorem galvin [Fintype V] [Finite E] (hb : M.underlying.IsBipartite) :
    M.lineGraph.IsChoiceNumber (chromaticIndex M) ∧ chromaticIndex M = M.maxDegree := by
  have h := M.listColorable_maxDegree hb
  have he := (M.chromaticIndex_le_of_isListColorable h).antisymm M.maxDegree_le_chromaticIndex
  refine ⟨⟨he ▸ h, fun k hk hcol => ?_⟩, he⟩
  exact hk.not_ge (M.chromaticIndex_le_of_isListColorable hcol)

end SimpleGraph.EdgeIndexedMultigraph
