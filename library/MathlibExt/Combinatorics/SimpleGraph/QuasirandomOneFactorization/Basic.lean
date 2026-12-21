/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Family
public import MathlibExt.Combinatorics.SimpleGraph.EdgeColoring
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith

/-!
# One-factorizations of quasirandom graphs: basic tools

Tools for the proof of Theorem 3.3 of S. Shan, *Chromatic index of dense quasirandom graphs*,
J. Combin. Theory Ser. B 157 (2022), 429–450, in the case of graphs.

A graph given as a finite set of two-element vertex sets is turned into a `SimpleGraph`; degrees,
edge counts between disjoint sets, lower regularity and edge colourings transfer. A matching is
recorded by its partner map: an involution `f : V → V` whose fixed points are the unmatched
vertices and with `v` adjacent to `f v` whenever `f v ≠ v`. The colour classes of a proper edge
colouring are matchings of this kind.

The last result is the final step of Shan's proof: if the vertex set is split into two parts and
a $d$-regular graph has pairwise edge-disjoint perfect matchings, at most $d$ of them, covering
every edge inside a part, then the remaining edges form a regular bipartite graph, which Kőnig's
theorem colours, so the graph has a proper edge colouring with $d$ colours.

## Main definitions

* `ofFinsetGraph`: the simple graph of a finite set of vertex sets.
* `IsMatchingMap`: a matching given by its partner map.
* `PairwiseEdgeDisjoint`: a family of matchings no two of which share an edge.
* `colorClassMap`: the partner map of a colour class of a proper edge colouring.

## Main results

* `degree_ofFinsetGraph`, `eBetween_eq_card_adj`, `le_card_adj_of_isLowerRegGraphOn`,
  `edgeColorable_of_isProperSym2Coloring`: the transfer lemmas.
* `isMatchingMap_colorClassMap`: colour classes are matchings.
* `exists_isProperSym2Coloring_of_perfectMatchings`: the final step of Shan's proof.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.QuasirandomOneFactorization

open Finset
open MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted
  (IsProperSym2Coloring IsProperEdgeColoring konig_line_coloring)

section Bridge

variable {V : Type*} [DecidableEq V]

-- **The simple graph of a finite set of vertex sets.** Let $V$ be a type and let $G$ be a
-- finite set of finite subsets of $V$. The simple graph of $G$ is the simple graph on $V$ in which
-- two vertices $u$ and $v$ are adjacent if and only if $u \ne v$ and $\{u, v\} \in G$. Elements of
-- $G$ that do not have exactly two elements contribute no edges.
def ofFinsetGraph (G : Finset (Finset V)) : _root_.SimpleGraph V where
  Adj u v := u ≠ v ∧ ({u, v} : Finset V) ∈ G
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (G : Finset (Finset V)) : DecidableRel (ofFinsetGraph G).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ({u, v} : Finset V) ∈ G))

-- **Adjacency in the simple graph of a finite graph.** $u \sim v$ iff $u \ne v$ and
-- $\{u, v\} \in G$.
private theorem ofFinsetGraph_adj {G : Finset (Finset V)} {u v : V} :
    (ofFinsetGraph G).Adj u v ↔ u ≠ v ∧ ({u, v} : Finset V) ∈ G :=
  Iff.rfl

-- **A two-element set through a given vertex.** If $|e| = 2$ and $z \in e$, then
-- $e = \{z, w\}$ for some $w \ne z$.
private theorem exists_eq_pair_of_mem {e : Finset V} (he : e.card = 2) {z : V} (hz : z ∈ e) :
    ∃ w, w ≠ z ∧ e = {z, w} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he
  rcases Finset.mem_insert.mp hz with rfl | h
  · exact ⟨y, hxy.symm, rfl⟩
  · rw [Finset.mem_singleton] at h
    subst h
    exact ⟨x, hxy, Finset.pair_comm _ _⟩

-- **Degrees transfer.** If every element of $G$ has two elements, the degree of $v$ in
-- `ofFinsetGraph G` is the number of elements of $G$ containing $v$.
theorem degree_ofFinsetGraph [Fintype V] {G : Finset (Finset V)} (hG : ∀ e ∈ G, e.card = 2)
    (v : V) : (ofFinsetGraph G).degree v = LinearHypergraph.degree G v := by
  unfold LinearHypergraph.degree
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => ({v, w} : Finset V)) ?_ ?_ ?_
  · intro w hw
    rw [_root_.SimpleGraph.mem_neighborFinset, ofFinsetGraph_adj] at hw
    exact Finset.mem_filter.mpr ⟨hw.2, Finset.mem_insert_self v {w}⟩
  · intro w₁ hw₁ w₂ _ h
    rw [_root_.SimpleGraph.mem_neighborFinset, ofFinsetGraph_adj] at hw₁
    have hmem : w₁ ∈ ({v, w₂} : Finset V) := by
      rw [← h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
    rcases Finset.mem_insert.mp hmem with h1 | h1
    · exact absurd h1.symm hw₁.1
    · exact Finset.mem_singleton.mp h1
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨w, hwv, rfl⟩ := exists_eq_pair_of_mem (hG e he.1) he.2
    refine ⟨w, ?_, rfl⟩
    rw [_root_.SimpleGraph.mem_neighborFinset, ofFinsetGraph_adj]
    exact ⟨hwv.symm, he.1⟩

-- **Edge counts transfer.** For disjoint $S, T$, $e_G(S, T)$ is the number of pairs
-- $(s, t) \in S \times T$ adjacent in `ofFinsetGraph G`.
private theorem eBetween_eq_card_adj {G : Finset (Finset V)} {S T : Finset V} (hST : Disjoint S T) :
    LinearHypergraph.eBetween G S T =
      ((S ×ˢ T).filter fun q => (ofFinsetGraph G).Adj q.1 q.2).card := by
  unfold LinearHypergraph.eBetween
  congr 1
  refine Finset.filter_congr fun q hq => ?_
  rw [Finset.mem_product] at hq
  have hne : q.1 ≠ q.2 := fun h => Finset.disjoint_left.mp hST hq.1 (h ▸ hq.2)
  rw [ofFinsetGraph_adj]
  exact ⟨fun h => ⟨hne, h⟩, fun h => h.2⟩

-- **Lower regularity transfers.** If $G$ is lower $(p, \varepsilon)$-regular on the whole
-- vertex set and $S, T$ are disjoint with $|S|, |T| \ge \varepsilon |V|$, then at least
-- $(p - \varepsilon)|S||T|$ pairs of $S \times T$ are adjacent in `ofFinsetGraph G`.
theorem le_card_adj_of_isLowerRegGraphOn [Fintype V] {G : Finset (Finset V)} {p ε : ℝ}
    (h : LinearHypergraph.IsLowerRegGraphOn Finset.univ G p ε) {S T : Finset V}
    (hST : Disjoint S T) (hS : ε * Fintype.card V ≤ S.card) (hT : ε * Fintype.card V ≤ T.card) :
    (p - ε) * S.card * T.card ≤
      (((S ×ˢ T).filter fun q => (ofFinsetGraph G).Adj q.1 q.2).card : ℝ) := by
  have key := h S (Finset.subset_univ _) T (Finset.subset_univ _) hST
    (by rwa [Finset.card_univ]) (by rwa [Finset.card_univ])
  rwa [eBetween_eq_card_adj hST] at key

-- **Edge colourings transfer.** If every element of $G$ has two elements, $k > 0$, and $c$ is
-- a proper colouring of the unordered pairs of `ofFinsetGraph G` with colours in
-- $\{0, \dots, k-1\}$, then $G$ is $k$-edge-colourable.
theorem edgeColorable_of_isProperSym2Coloring {G : Finset (Finset V)}
    (hG : ∀ e ∈ G, e.card = 2) {k : ℕ} (hk : 0 < k) {c : Sym2 V → Fin k}
    (hc : IsProperSym2Coloring (ofFinsetGraph G) c) : LinearHypergraph.EdgeColorable G k := by
  classical
  let c' : Finset V → Fin k := fun e =>
    if h : ∃ q : V × V, e = {q.1, q.2} then c s(h.choose.1, h.choose.2) else ⟨0, hk⟩
  have hc' : ∀ x y : V, c' {x, y} = c s(x, y) := by
    intro x y
    have h : ∃ q : V × V, ({x, y} : Finset V) = {q.1, q.2} := ⟨(x, y), rfl⟩
    simp only [c']
    rw [dite_eq_left h]
    have hq := h.choose_spec
    generalize h.choose = q at hq ⊢
    congr 1
    apply Sym2.ext
    intro z
    rw [Sym2.mem_iff, Sym2.mem_iff]
    have h1 : z ∈ ({x, y} : Finset V) ↔ z ∈ ({q.1, q.2} : Finset V) := by rw [← hq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    exact h1.symm
  refine ⟨c', fun e he f hf hef hint => ?_⟩
  obtain ⟨z, hz⟩ := hint
  rw [Finset.mem_inter] at hz
  obtain ⟨a, haz, rfl⟩ := exists_eq_pair_of_mem (hG e he) hz.1
  obtain ⟨b, hbz, rfl⟩ := exists_eq_pair_of_mem (hG f hf) hz.2
  have hab : a ≠ b := by
    rintro rfl
    exact hef rfl
  rw [hc', hc']
  exact hc ⟨haz.symm, he⟩ ⟨hbz.symm, hf⟩ hab

end Bridge

section Matchings

variable {V : Type*}

-- **Matching given by a partner map.** Let $G$ be a simple graph on a vertex set $V$. A map
-- $f : V \to V$ is the partner map of a matching of $G$ when $f(f(v)) = v$ for every vertex $v$ and
-- $v$ is adjacent to $f(v)$ in $G$ for every vertex $v$ with $f(v) \ne v$. The edges $\{v, f(v)\}$
-- with $f(v) \ne v$ then form a matching of $G$, and the fixed points of $f$ are the unmatched
-- vertices.
structure IsMatchingMap (G : _root_.SimpleGraph V) (f : V → V) : Prop where
  invol : ∀ v, f (f v) = v
  adj : ∀ v, f v ≠ v → G.Adj v (f v)

-- **Pairwise edge-disjoint partner maps.** Let $V$ be a type and let $(f_i)_{i \in \iota}$ be a
-- family of maps $f_i : V \to V$. The family is pairwise edge-disjoint when $f_i(v) \ne f_j(v)$ for
-- all indices $i \ne j$ and all $v \in V$ with $f_i(v) \ne v$.
def PairwiseEdgeDisjoint {ι : Type*} (f : ι → V → V) : Prop :=
  ∀ i j, i ≠ j → ∀ v, f i v ≠ v → f i v ≠ f j v

variable {G : _root_.SimpleGraph V} {f : V → V}

-- A partner map is injective.
theorem IsMatchingMap.injective (hf : IsMatchingMap G f) : Function.Injective f :=
  Function.LeftInverse.injective hf.invol

-- For a partner map, $f(v) = w$ iff $f(w) = v$.
theorem IsMatchingMap.eq_comm (hf : IsMatchingMap G f) {v w : V} : f v = w ↔ f w = v :=
  ⟨fun h => by rw [← h, hf.invol], fun h => by rw [← h, hf.invol]⟩

-- A partner map that moves $v$ also moves $f(v)$.
theorem IsMatchingMap.apply_ne_self (hf : IsMatchingMap G f) {v : V} (h : f v ≠ v) :
    f (f v) ≠ f v := by
  rw [hf.invol]
  exact Ne.symm h

-- **Colour class as a partner map.** Let $H$ be a simple graph on a vertex set $V$, let $c$
-- assign a colour in $K$ to every unordered pair of vertices, and let $i \in K$. The colour-$i$
-- partner map of $c$ sends a vertex $v$ to a neighbour $w$ of $v$ in $H$ with $c(\{v, w\}) = i$ if
-- such a neighbour exists (an arbitrary one if there are several), and to $v$ itself otherwise.
noncomputable def colorClassMap {K : Type*} (H : _root_.SimpleGraph V) (c : Sym2 V → K) (i : K)
    (v : V) : V :=
  open Classical in
  if h : ∃ w, H.Adj v w ∧ c s(v, w) = i then h.choose else v

variable {K : Type*} {H : _root_.SimpleGraph V} {c : Sym2 V → K}

-- In a proper colouring, the partner of $v$ in colour $i$ is the neighbour $w$ with
-- $c(\{v, w\}) = i$.
theorem colorClassMap_eq_of_adj (hc : IsProperSym2Coloring H c) {i : K} {v w : V}
    (h : H.Adj v w) (hi : c s(v, w) = i) : colorClassMap H c i v = w := by
  unfold colorClassMap
  split_ifs with hex
  · by_contra hne
    exact hc hex.choose_spec.1 h hne (hex.choose_spec.2.trans hi.symm)
  · exact absurd ⟨w, h, hi⟩ hex

-- A matched vertex is adjacent to its partner, and the edge has colour $i$.
theorem colorClassMap_spec {i : K} {v : V} (h : colorClassMap H c i v ≠ v) :
    H.Adj v (colorClassMap H c i v) ∧ c s(v, colorClassMap H c i v) = i := by
  unfold colorClassMap at h ⊢
  split_ifs at h ⊢ with hex
  · exact hex.choose_spec
  · exact absurd rfl h

-- A vertex at which colour $i$ is missing is unmatched.
private theorem colorClassMap_eq_self {i : K} {v : V} (h : ∀ w, H.Adj v w → c s(v, w) ≠ i) :
    colorClassMap H c i v = v := by
  unfold colorClassMap
  split_ifs with hex
  · obtain ⟨hadj, hci⟩ := hex.choose_spec
    exact absurd hci (h _ hadj)
  · rfl

-- **Colour classes are matchings.** Let $H$ be a simple graph on a vertex set $V$ and let $c$
-- assign a colour in $K$ to every unordered pair of vertices so that $c$ is a proper colouring of
-- $H$: $c(\{x, y\}) \ne c(\{x, z\})$ whenever $y \ne z$ are both neighbours of $x$ in $H$. For a
-- colour $i$, let $f_i$ send each vertex $v$ to a neighbour $w$ with $c(\{v, w\}) = i$ if there is
-- one, and to $v$ otherwise. Then $f_i$ is the partner map of a matching of $H$: $f_i(f_i(v)) = v$
-- for every $v$, and $v$ is adjacent to $f_i(v)$ whenever $f_i(v) \ne v$.
theorem isMatchingMap_colorClassMap (hc : IsProperSym2Coloring H c) (i : K) :
    IsMatchingMap H (colorClassMap H c i) := by
  refine ⟨fun v => ?_, fun v hv => (colorClassMap_spec hv).1⟩
  by_cases hv : colorClassMap H c i v = v
  · rw [hv, hv]
  · obtain ⟨hadj, hci⟩ := colorClassMap_spec hv
    refine colorClassMap_eq_of_adj hc hadj.symm ?_
    rw [Sym2.eq_swap]
    exact hci

end Matchings

section Assembly

variable {V : Type*} [Fintype V]

/-- **The last step of Shan's proof.** Let $G$ be a simple graph on a finite vertex set $V$ in
which every vertex has degree $d$, where $d > 0$, and let $A \subseteq V$. Let $\kappa$ be a
finite index set with $|\kappa| \le d$ and let $(P_j)_{j \in \kappa}$ be maps $P_j : V \to V$ that
are pairwise edge-disjoint perfect matchings of $G$: for all $j$ and $v$, $P_j(P_j(v)) = v$,
$P_j(v) \ne v$ and $v$ is adjacent to $P_j(v)$, and $P_i(v) \ne P_j(v)$ whenever $i \ne j$.
Suppose that for every edge $uw$ of $G$ with $u, w \in A$ or $u, w \notin A$ there is a $j$ with
$P_j(u) = w$. Then $G$ admits a proper edge colouring with $d$ colours: a map $c$ from the unordered
pairs of vertices to $\{0, \dots, d-1\}$ with $c(\{x, y\}) \ne c(\{x, z\})$ whenever $y \ne z$
are both neighbours of $x$.

The proof colours the edges outside the matchings, which form a $(d - |\kappa|)$-regular
bipartite graph with parts $A$ and $V \setminus A$, by Kőnig's theorem.

Source: [S. Shan, *Chromatic index of dense quasirandom graphs* (proof of Theorem
3.3)][shan2022chromatic].
-/
theorem exists_isProperSym2Coloring_of_perfectMatchings
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d)
    (hreg : ∀ v, G.degree v = d) (A : Finset V) {κ : Type*} [Fintype κ]
    (P : κ → V → V) (hP : ∀ j, IsMatchingMap G (P j)) (hperf : ∀ j v, P j v ≠ v)
    (hdisj : PairwiseEdgeDisjoint P)
    (hcover : ∀ u w, G.Adj u w → (u ∈ A ↔ w ∈ A) → ∃ j, P j u = w)
    (hcard : Fintype.card κ ≤ d) :
    ∃ c : Sym2 V → Fin d, IsProperSym2Coloring G c := by
  classical
  let R : _root_.SimpleGraph V :=
    { Adj := fun u w => G.Adj u w ∧ ∀ j, P j u ≠ w
      symm := ⟨fun u w h => ⟨h.1.symm, fun j hj => h.2 j (by rw [← hj, (hP j).invol])⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  have hRadj : ∀ u w, R.Adj u w ↔ G.Adj u w ∧ ∀ j, P j u ≠ w := fun _ _ => Iff.rfl
  have hbip : R.IsBipartiteWith {v | v ∈ A} {v | v ∉ A} := by
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro v hv hv'
      exact hv' hv
    · intro u w h
      rw [hRadj] at h
      by_cases hu : u ∈ A <;> by_cases hw : w ∈ A
      · obtain ⟨j, hj⟩ := hcover u w h.1 (iff_of_true hu hw)
        exact absurd hj (h.2 j)
      · exact Or.inl ⟨hu, hw⟩
      · exact Or.inr ⟨hu, hw⟩
      · obtain ⟨j, hj⟩ := hcover u w h.1 (iff_of_false hu hw)
        exact absurd hj (h.2 j)
  have himg : ∀ v, (Finset.univ.image fun j => P j v).card = Fintype.card κ := by
    intro v
    rw [Finset.card_image_of_injective _ ?_, Finset.card_univ]
    intro i j hij
    by_contra hne
    exact hdisj i j hne v (hperf i v) hij
  have hRdeg : ∀ v, R.degree v + Fintype.card κ = d := by
    intro v
    have hsub : (Finset.univ.image fun j => P j v) ⊆ G.neighborFinset v := by
      intro w hw
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
      rw [_root_.SimpleGraph.mem_neighborFinset]
      exact (hP j).adj v (hperf j v)
    have hRn : R.neighborFinset v = G.neighborFinset v \ (Finset.univ.image fun j => P j v) := by
      ext w
      rw [_root_.SimpleGraph.mem_neighborFinset, Finset.mem_sdiff,
        _root_.SimpleGraph.mem_neighborFinset, hRadj]
      constructor
      · intro h
        refine ⟨h.1, fun hw => ?_⟩
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hw
        exact h.2 j hj
      · intro h
        exact ⟨h.1, fun j hj => h.2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)⟩
    have hle := Finset.card_le_card hsub
    rw [himg, _root_.SimpleGraph.card_neighborFinset_eq_degree, hreg] at hle
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hRn, Finset.card_sdiff_of_subset hsub,
      himg, _root_.SimpleGraph.card_neighborFinset_eq_degree, hreg]
    omega
  have hRmax : R.maxDegree ≤ d - Fintype.card κ :=
    _root_.SimpleGraph.maxDegree_le_of_forall_degree_le (G := R) _
      (fun v => by have := hRdeg v; omega)
  obtain ⟨C, hC⟩ := konig_line_coloring R hbip.isBipartite
  have hlt : ∀ z (hz : z ∈ R.edgeSet), Fintype.card κ + (C ⟨z, hz⟩ : ℕ) < d := by
    intro z hz
    have := (C ⟨z, hz⟩).isLt
    omega
  let e := Fintype.equivFin κ
  let c : Sym2 V → Fin d := fun z =>
    if h : ∃ j, ∃ u w, z = s(u, w) ∧ P j u = w then Fin.castLE hcard (e h.choose)
    else if hz : z ∈ R.edgeSet then ⟨Fintype.card κ + C ⟨z, hz⟩, hlt z hz⟩ else ⟨0, hd⟩
  have hc1 : ∀ j x y, P j x = y → c s(x, y) = Fin.castLE hcard (e j) := by
    intro j x y hj
    have h : ∃ j, ∃ u w, s(x, y) = s(u, w) ∧ P j u = w := ⟨j, x, y, rfl, hj⟩
    have hch : h.choose = j := by
      have hspec := h.choose_spec
      generalize h.choose = j0 at hspec ⊢
      obtain ⟨u, w, huw, hPuw⟩ := hspec
      have hxu : P j0 x = y := by
        rcases Sym2.eq_iff.mp huw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          exact hPuw
        · rw [h1, h2]
          exact (hP _).eq_comm.mp hPuw
      by_contra hne
      exact hdisj j0 j hne x (hperf _ x) (hxu.trans hj.symm)
    simp only [c]
    rw [dite_eq_left h, hch]
  have hc2 : ∀ x y (hxy : R.Adj x y), c s(x, y) =
      ⟨Fintype.card κ + C ⟨s(x, y), R.mem_edgeSet.mpr hxy⟩, hlt _ (R.mem_edgeSet.mpr hxy)⟩ := by
    intro x y hxy
    have hn : ¬ ∃ j, ∃ u w, s(x, y) = s(u, w) ∧ P j u = w := by
      rintro ⟨j, u, w, huw, hPuw⟩
      have hR := (hRadj x y).mp hxy
      rcases Sym2.eq_iff.mp huw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hR
        exact hR.2 j hPuw
      · rw [h1, h2] at hR
        exact hR.2 j ((hP j).eq_comm.mp hPuw)
    simp only [c]
    rw [dite_eq_right hn, dite_eq_left (R.mem_edgeSet.mpr hxy)]
  have hsplit : ∀ x y, G.Adj x y → (∃ j, P j x = y) ∨ R.Adj x y := by
    intro x y h
    by_cases hj : ∃ j, P j x = y
    · exact Or.inl hj
    · refine Or.inr ((hRadj x y).mpr ⟨h, fun j hj' => hj ⟨j, hj'⟩⟩)
  refine ⟨c, ?_⟩
  intro x y z hxy hxz hyz heq
  have hval := congrArg Fin.val heq
  rcases hsplit x y hxy with ⟨i, hi⟩ | hy <;> rcases hsplit x z hxz with ⟨j, hj⟩ | hz
  · rw [hc1 i x y hi, hc1 j x z hj] at hval
    simp only [Fin.val_castLE] at hval
    have hij : i = j := e.injective (Fin.ext hval)
    subst hij
    exact hyz (hi.symm.trans hj)
  · rw [hc1 i x y hi, hc2 x z hz] at hval
    simp only [Fin.val_castLE] at hval
    have := (e i).isLt
    omega
  · rw [hc2 x y hy, hc1 j x z hj] at hval
    simp only [Fin.val_castLE] at hval
    have := (e j).isLt
    omega
  · rw [hc2 x y hy, hc2 x z hz] at hval
    have hCeq : C ⟨s(x, y), R.mem_edgeSet.mpr hy⟩ = C ⟨s(x, z), R.mem_edgeSet.mpr hz⟩ := by
      apply Fin.ext
      simp only at hval
      omega
    exact hC hy hz hyz hCeq

end Assembly

end MathlibExt.Combinatorics.QuasirandomOneFactorization
