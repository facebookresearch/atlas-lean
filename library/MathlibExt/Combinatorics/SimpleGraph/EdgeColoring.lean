/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Combinatorics.Hall.Basic

@[expose] public section

section
namespace MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted

/-!
# Edge coloring landmarks

Records Vizing and König edge-coloring theorems.
-/

/-- **Proper edge coloring.** Let $G$ be a simple graph on $V$. An edge labeling $C$ of $G$ with
colors in $K$ is a proper edge coloring when any two distinct edges of $G$ that share a vertex
receive different colors: whenever a vertex $v$ is adjacent to $w_1$ and to $w_2$ with
$w_1 \ne w_2$, the edges $v w_1$ and $v w_2$ have different colors under $C$. -/
def IsProperEdgeColoring {V K : Type*} {G : _root_.SimpleGraph V}
    (C : G.EdgeLabeling K) : Prop :=
  ∀ {v w₁ w₂ : V} (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂), w₁ ≠ w₂ →
    C ⟨Sym2.mk v w₁, G.mem_edgeSet.mpr h₁⟩ ≠ C ⟨Sym2.mk v w₂, G.mem_edgeSet.mpr h₂⟩

-- Count the edges whose chosen endpoint lies in a given set of vertices.
private lemma card_regular_preimage {E V : Type*} [Fintype E] [DecidableEq V]
    (p : E → V) {d : ℕ} (h : ∀ v, (Finset.univ.filter fun e => p e = v).card = d)
    (S : Finset V) : (Finset.univ.filter fun e => p e ∈ S).card = S.card * d := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter]
  exact Finset.sum_const_nat fun v _ => h v

/-- Deleting one marked edge at each vertex lowers every degree by one. Let `E` be a finite type of
edges, let `p : E → V` choose an endpoint of each edge, and let `pick` mark a family of edges such
that `p ∘ pick` is a bijection, so that every vertex is the chosen endpoint of exactly one marked
edge. If every vertex is the chosen endpoint of `d + 1` edges, then every vertex `v` is the chosen
endpoint of `d` unmarked edges. -/
private lemma card_fiber_unmarked {E V ι : Type*} [Fintype E] [DecidableEq V] (p : E → V)
    (pick : ι → E) [Fintype {e // e ∉ Set.range pick}] (hpick : Function.Bijective (p ∘ pick))
    {d : ℕ} (h : ∀ v, (Finset.univ.filter fun e => p e = v).card = d + 1) (v : V) :
    (Finset.univ.filter fun e : {e // e ∉ Set.range pick} => p e.val = v).card = d := by
  classical
  obtain ⟨i, rfl⟩ := hpick.surjective v
  have hi : pick i ∈ Finset.univ.filter fun e => p e = (p ∘ pick) i := by simp
  rw [← Nat.add_sub_cancel (n := d) (m := 1), ← h, ← Finset.card_erase_of_mem hi,
    ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext e
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨fun hei => e.prop ⟨i, hei.symm⟩, he⟩
  · rintro ⟨hne, he⟩
    refine ⟨⟨e, ?_⟩, he, rfl⟩
    rintro ⟨j, rfl⟩
    exact hne (congrArg pick (hpick.injective he))

/-- Adding a new color for the marked edges keeps a coloring proper on one side of the graph. Let
`p : E → V` choose an endpoint of each edge and let `pick` mark a family of edges whose chosen
endpoints are distinct, that is, `p ∘ pick` is injective. Let `C` color the unmarked edges so that
unmarked edges with the same chosen endpoint and the same color are equal. Give every marked edge
the color `0` and every unmarked edge the successor of its color under `C`. Then two edges `e₁` and
`e₂` with the same chosen endpoint and the same new color are equal. -/
private lemma eq_of_extended_color_eq {E V ι : Type*} (p : E → V) (pick : ι → E)
    [DecidablePred (· ∈ Set.range pick)] (hpick : Function.Injective (p ∘ pick)) {d : ℕ}
    (C : {e // e ∉ Set.range pick} → Fin d)
    (hC : ∀ e₁ e₂, p e₁.val = p e₂.val → C e₁ = C e₂ → e₁ = e₂) (e₁ e₂ : E) (hp : p e₁ = p e₂)
    (hcolor : (if h : e₁ ∈ Set.range pick then 0 else (C ⟨e₁, h⟩).succ) =
      if h : e₂ ∈ Set.range pick then 0 else (C ⟨e₂, h⟩).succ) : e₁ = e₂ := by
  split_ifs at hcolor with h₁ h₂ h₂
  · obtain ⟨i, rfl⟩ := h₁
    obtain ⟨j, rfl⟩ := h₂
    exact congrArg pick (hpick hp)
  · exact (Fin.succ_ne_zero _ hcolor.symm).elim
  · exact (Fin.succ_ne_zero _ hcolor).elim
  · exact congrArg Subtype.val (hC _ _ hp (Fin.succ_inj.mp hcolor))

/-- König's line coloring, regular multigraph case: a `d`-regular bipartite
multigraph (given by endpoint projections) is `d`-edge-colorable. The proof
extracts a perfect matching by Hall's theorem and inducts. Shared API also
used by the multigraph Galvin development. -/
theorem multigraph_regular_color.{u, v} (d : ℕ) (A B : Type u) (E : Type v)
    [Finite A] [DecidableEq A] [Finite B] [DecidableEq B]
    [Fintype E]
    (l : E → A) (r : E → B)
    (hL : ∀ a, (Finset.univ.filter (fun e => l e = a)).card = d)
    (hR : ∀ b, (Finset.univ.filter (fun e => r e = b)).card = d) :
    ∃ C : E → Fin d,
      (∀ e₁ e₂, l e₁ = l e₂ → C e₁ = C e₂ → e₁ = e₂) ∧
      (∀ e₁ e₂, r e₁ = r e₂ → C e₁ = C e₂ → e₁ = e₂) := by
  classical
  induction d generalizing A B E l r with
  | zero =>
    have hEmpty : IsEmpty E := by
      constructor
      intro e
      have hmem : e ∈ Finset.univ.filter (fun e' : E => l e' = l e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩
      have hempty : Finset.univ.filter (fun e' : E => l e' = l e) = ∅ :=
        Finset.card_eq_zero.mp (hL (l e))
      rw [hempty] at hmem
      exact Finset.notMem_empty e hmem
    exact ⟨fun e => (hEmpty.false e).elim, fun e₁ => (hEmpty.false e₁).elim,
      fun e₁ => (hEmpty.false e₁).elim⟩
  | succ d ih =>
    classical
    have := Fintype.ofFinite A
    have := Fintype.ofFinite B
    -- Hall condition
    have hall : ∀ S : Finset A, S.card ≤
        (S.biUnion (fun a => (Finset.univ.filter (fun e : E => l e = a)).image r)).card := by
      intro S
      -- Every edge out of S ends in its neighborhood. Count both preimages.
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos d)
      rw [← card_regular_preimage l hL, ← card_regular_preimage r hR]
      apply Finset.card_le_card
      intro e he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ?_⟩
      exact ⟨l e, (Finset.mem_filter.mp he).2, Finset.mem_image.mpr
        ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
    -- matching
    obtain ⟨f, hf_inj, hf_ex⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective
        (fun a => (Finset.univ.filter (fun e : E => l e = a)).image r)).mp hall
    have hex : ∀ a, ∃ e : E, l e = a ∧ r e = f a := by
      intro a
      have hmem := hf_ex a
      rw [Finset.mem_image] at hmem
      obtain ⟨e, he_mem, he_eq⟩ := hmem
      exact ⟨e, (Finset.mem_filter.mp he_mem).2, he_eq⟩
    choose pick hpickL hpickR using hex
    -- card equality and bijectivity
    have hcard_eq : Fintype.card A = Fintype.card B := by
      apply Nat.mul_right_cancel (Nat.succ_pos d)
      calc
        _ = Fintype.card E := by simpa using (card_regular_preimage l hL Finset.univ).symm
        _ = _ := by simpa using card_regular_preimage r hR Finset.univ
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩
    -- the matching meets each side in a bijection
    have hl_bij : Function.Bijective (l ∘ pick) := by
      rw [show l ∘ pick = id from funext hpickL]
      exact Function.bijective_id
    have hr_bij : Function.Bijective (r ∘ pick) := by
      rwa [show r ∘ pick = f from funext hpickR]
    -- color the remaining edges, then give the matching its own color
    obtain ⟨C', hC'L, hC'R⟩ := ih A B {e : E // e ∉ Set.range pick} (fun e => l e.val)
      (fun e => r e.val) (card_fiber_unmarked l pick hl_bij hL)
      (card_fiber_unmarked r pick hr_bij hR)
    exact ⟨fun e => if h : e ∈ Set.range pick then 0 else (C' ⟨e, h⟩).succ,
      eq_of_extended_color_eq l pick hl_bij.injective C' hC'L,
      eq_of_extended_color_eq r pick hr_bij.injective C' hC'R⟩

-- Each original edge uses one of the d slots on this side of the graph.
private lemma card_stubs {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (p : E → V) {d : ℕ} (h : ∀ v, (Finset.univ.filter fun e => p e = v).card ≤ d) :
    Fintype.card (Σ v, Fin (d - (Finset.univ.filter fun e => p e = v).card)) =
      Fintype.card V * d - Fintype.card E := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [Finset.sum_tsub_distrib _ (f := fun _ => d) (fun v _ => h v),
    Finset.sum_card_fiberwise_eq_card_filter]
  simp

/-- Filling every free slot with a dummy edge makes one side of the graph regular. Let `E` be a
finite type of edges and let `p : E → V` choose an endpoint of each edge such that every vertex is
the chosen endpoint of at most `d` edges. A vertex that is the chosen endpoint of `k` edges has
`d - k` free slots. Let `S` be a finite type of dummy edges, let the equivalence `σ` match them with
the free slots, and let the chosen endpoint of a dummy edge be the vertex of its slot. Then every
vertex `v` is the chosen endpoint of exactly `d` edges, dummy edges included. -/
private lemma card_padded_fiber {E V S : Type*} [Fintype E] [Fintype S] [DecidableEq V]
    (p : E → V) {d : ℕ} (h : ∀ v, (Finset.univ.filter fun e => p e = v).card ≤ d)
    (σ : S ≃ Σ v, Fin (d - (Finset.univ.filter fun e => p e = v).card)) (v : V) :
    (Finset.univ.filter fun e : E ⊕ S => Sum.elim p (fun s => (σ s).1) e = v).card = d := by
  have hslots : Fintype.card {s // (σ s).1 = v} =
      d - (Finset.univ.filter fun e => p e = v).card := by
    rw [Fintype.card_congr ((σ.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype v)),
      Fintype.card_fin]
  rw [← Fintype.card_subtype, Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
  exact (congrArg₂ (· + ·) (Fintype.card_subtype _) hslots).trans (Nat.add_sub_cancel' (h v))

/-- König's line coloring, bounded-degree multigraph case: a bipartite
multigraph of maximum degree at most `d` is `d`-edge-colorable. The proof
pads both sides with dummy edges to reach the regular case. Shared API also
used by the multigraph Galvin development. -/
theorem multigraph_bounded_color.{u, v} (d : ℕ) (A B : Type u) (E : Type v)
    [Finite A] [DecidableEq A] [Finite B] [DecidableEq B]
    [Fintype E]
    (l : E → A) (r : E → B)
    (hL : ∀ a, (Finset.univ.filter (fun e => l e = a)).card ≤ d)
    (hR : ∀ b, (Finset.univ.filter (fun e => r e = b)).card ≤ d) :
    ∃ C : E → Fin d,
      (∀ e₁ e₂, l e₁ = l e₂ → C e₁ = C e₂ → e₁ = e₂) ∧
      (∀ e₁ e₂, r e₁ = r e₂ → C e₁ = C e₂ → e₁ = e₂) := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  let lEmb : E → A ⊕ B := Sum.inl ∘ l
  let rEmb : E → B ⊕ A := Sum.inl ∘ r
  have hdegL_le : ∀ x, (Finset.univ.filter fun e => lEmb e = x).card ≤ d := by
    rintro (a | b) <;> simp [lEmb, hL]
  have hdegR_le : ∀ y, (Finset.univ.filter fun e => rEmb e = y).card ≤ d := by
    rintro (b | a) <;> simp [rEmb, hR]
  have hcard_eq := calc
    _ = Fintype.card (A ⊕ B) * d - Fintype.card E := card_stubs lEmb hdegL_le
    _ = Fintype.card (B ⊕ A) * d - Fintype.card E := by
      rw [Fintype.card_sum, Fintype.card_sum, Nat.add_comm]
    _ = _ := (card_stubs rEmb hdegR_le).symm
  obtain ⟨C, hCL, hCR⟩ := multigraph_regular_color d (A ⊕ B) (B ⊕ A) _ _ _
    (card_padded_fiber lEmb hdegL_le (Equiv.refl _))
    (card_padded_fiber rEmb hdegR_le (Fintype.equivOfCardEq hcard_eq))
  exact ⟨fun e => C (Sum.inl e),
    fun _ _ he hC => Sum.inl_injective (hCL _ _ (congrArg Sum.inl he) hC),
    fun _ _ he hC => Sum.inl_injective (hCR _ _ (congrArg Sum.inl he) hC)⟩

-- The edges assigned to v inject into the edges incident to v, for either endpoint choice.
private lemma card_endpoint_fiber_le_maxDegree {V : Type*} (G : _root_.SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (p : G.edgeSet → V)
    (hp : ∀ e, p e ∈ e.val) (v : V) :
    (Finset.univ.filter fun e => p e = v).card ≤ G.maxDegree := by
  refine le_trans ?_ (G.degree_le_maxDegree v)
  rw [← G.card_incidenceFinset_eq_degree v]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro e he
  exact SimpleGraph.mem_incidenceFinset.mpr ⟨e.prop, (Finset.mem_filter.mp he).2 ▸ hp e⟩

/--
**König's line coloring theorem.** Every finite bipartite simple graph $G$ has a proper edge
coloring with $\Delta(G)$ colors, where $\Delta(G)$ is the maximum degree of $G$.

Since every proper edge coloring of $G$ needs at least $\Delta(G)$ colors, the edge chromatic
number of $G$ equals $\Delta(G)$.

Proves `Wanted` entry `konig_line_coloring`.

Source: D. Konig, Theorie der endlichen und unendlichen Graphen, Akademische Verlagsgesellschaft
(1936).
-/
theorem konig_line_coloring :
    ∀ {V : Type*} (G : _root_.SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      G.IsBipartite → ∃ C : G.EdgeLabeling (Fin G.maxDegree), IsProperEdgeColoring C := by
  intro V G _ _ hb
  obtain ⟨s, t, hst⟩ := SimpleGraph.IsBipartite.exists_isBipartiteWith hb
  classical
  have hor : ∀ e : ↥G.edgeSet, ∃ a b, a ∈ s ∧ b ∈ t ∧ Sym2.mk a b = e.val := by
    intro e
    obtain ⟨v, hv⟩ := e
    induction v using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := G.mem_edgeSet.mp hv
      rcases hst.mem_of_adj hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨a, b, ha, hb, rfl⟩
      · exact ⟨b, a, hb, ha, Sym2.eq_swap⟩
  choose l r hls hrt hsym using hor
  obtain ⟨C, hCL, hCR⟩ := multigraph_bounded_color G.maxDegree V V ↥G.edgeSet l r
    (card_endpoint_fiber_le_maxDegree G l fun e => by rw [← hsym e]; exact Sym2.mem_mk_left ..)
    (card_endpoint_fiber_le_maxDegree G r fun e => by rw [← hsym e]; exact Sym2.mem_mk_right ..)
  refine ⟨fun e => C ⟨e.val, e.prop⟩, ?_⟩
  intro v w₁ w₂ h₁ h₂ hne hcon
  -- the endpoint of an edge at `v` on the side of `v` is `v`
  have hmem : ∀ w (h : G.Adj v w), v = l ⟨s(v, w), h⟩ ∨ v = r ⟨s(v, w), h⟩ := fun w h =>
    Sym2.mem_iff.mp (hsym ⟨s(v, w), h⟩ ▸ Sym2.mem_mk_left v w)
  have he : (⟨s(v, w₁), h₁⟩ : G.edgeSet) = ⟨s(v, w₂), h₂⟩ := by
    rcases hst.mem_of_adj h₁ with ⟨hv, _⟩ | ⟨hv, _⟩
    · have hl w h := (hmem w h).resolve_right (hst.disjoint.ne_of_mem hv (hrt _))
      exact hCL _ _ ((hl w₁ h₁).symm.trans (hl w₂ h₂)) hcon
    · have hr w h := (hmem w h).resolve_left (hst.disjoint.ne_of_mem (hls _) hv).symm
      exact hCR _ _ ((hr w₁ h₁).symm.trans (hr w₂ h₂)) hcon
  exact hne (Sym2.congr_right.mp (congrArg Subtype.val he))

/-- **Proper coloring of unordered pairs.** Let $G$ be a simple graph on $V$. A map $c$ that
assigns a color in $K$ to every unordered pair of elements of $V$ is a proper coloring of
unordered pairs for $G$ when, for all vertices $x, y, z$ such that $x$ is adjacent to both $y$ and
$z$ and $y \ne z$, the pairs $\{x, y\}$ and $\{x, z\}$ receive different colors under $c$.

Only pairs that are edges of $G$ are constrained, so the same map $c$ can be compared across
different graphs on $V$. -/
def IsProperSym2Coloring {V K : Type*} (G : _root_.SimpleGraph V)
    (c : Sym2 V → K) : Prop :=
  ∀ {x y z : V}, G.Adj x y → G.Adj x z → y ≠ z →
    c (Sym2.mk x y) ≠ c (Sym2.mk x z)

/-- **Proper colorings of unordered pairs restrict to proper edge colorings.** Let $G$ be a
simple graph on $V$ and let $c$ assign a color in $K$ to every unordered pair of elements of $V$.
If $c$ is a proper coloring of unordered pairs for $G$, then the edge labeling of $G$ that gives
each edge $e$ the color $c(e)$ is a proper edge coloring of $G$. -/
theorem isProperEdgeColoring_of_isProperSym2Coloring {V K : Type*}
    {G : _root_.SimpleGraph V} {c : Sym2 V → K}
    (hc : IsProperSym2Coloring G c) :
    IsProperEdgeColoring (fun e : G.edgeSet => c e.val) := by
  intro v w₁ w₂ h₁ h₂ hne
  exact hc h₁ h₂ hne

/-- **Proper colorings of unordered pairs pass to subgraphs.** Let $G$ and $H$ be simple graphs
on $V$ such that every edge of $H$ is an edge of $G$. If a map $c$ from unordered pairs of
elements of $V$ to $K$ is a proper coloring of unordered pairs for $G$, then it is also a proper
coloring of unordered pairs for $H$. -/
theorem IsProperSym2Coloring.mono {V K : Type*}
    {G H : _root_.SimpleGraph V}
    {c : Sym2 V → K} (hc : IsProperSym2Coloring G c) (hle : H ≤ G) :
    IsProperSym2Coloring H c := by
  intro x y z h1 h2 hne
  exact hc (hle h1) (hle h2) hne


end MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted
