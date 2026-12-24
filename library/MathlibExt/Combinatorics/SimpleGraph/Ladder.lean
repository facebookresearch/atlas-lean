/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Tactic.FinCases

/-!
# Ladders in graphs

A ladder of length `k` is the `2 × (k + 1)` grid graph `pathGraph 2 □ pathGraph (k + 1)`. A graph
`G` contains a ladder of length `k` when the grid embeds in `G` as an induced subgraph whose
vertices, apart from its corners, have no neighbours outside it (`SimpleGraph.ContainsLadder`).
Such a graph is made of the rest of the graph, the ladder, and the edges from the corners to the
rest; `SimpleGraph.attachLadder R N k` is the graph made of a graph `R`, a ladder of length `k`,
and edges from the corners to the sets `N i e` of vertices of `R`. Lengthening the ladder of
`attachLadder R N k` to length `k'` gives `attachLadder R N k'`.

## Main definitions

* `SimpleGraph.ContainsLadder G k`: `G` contains a ladder of length `k`.
* `SimpleGraph.attachLadder R N k`: the graph `R` with a ladder of length `k` attached at its
  corners.

## Main results

* `SimpleGraph.containsLadder_iff_exists_iso_attachLadder`: a graph contains a ladder of length
  `k` exactly when it is isomorphic to `attachLadder R N k` for some graph `R` and sets `N`.

## References

* [S. Chaplick, S. Kelk, R. Meuwese, M. Mihalák and G. Stamoulis, *Snakes and ladders: a treewidth
  story* (Section 2, p. 4: ladders and graphs containing them; Fig. 2, p. 5: lengthening a
  ladder)][chaplick2024snakes] (not read; unverified)
-/

public section

universe u v

namespace SimpleGraph

variable {V : Type u} {W : Type v}

/-- **Containing a ladder.** For a natural number $k$, the ladder of length $k$ is the
$2 \times (k + 1)$ grid graph, the box product `pathGraph 2 □ pathGraph (k + 1)` of a path on two
vertices and a path on $k + 1$ vertices, with vertices $(i, j)$ for $i \in \{0, 1\}$ and
$j \in \{0, \dots, k\}$. Its corners are the vertices in the columns $j = 0$ and $j = k$ (four of
them when $k \ge 1$). A graph $G$ contains a ladder of length $k$ when there is a graph embedding
$f$ of the grid into $G$ (an injective map under which two grid vertices are adjacent exactly when
their images are adjacent in $G$, so that the grid is an induced subgraph of $G$) such that every
grid vertex with a neighbour outside the image of $f$ is a corner.

Source: introduced here for every $k$; defined in [S. Chaplick, S. Kelk, R. Meuwese, M. Mihalák and
G. Stamoulis, *Snakes and ladders: a treewidth story* (Section 2, p. 4)][chaplick2024snakes]
(not read; unverified) for $k \ge 1$. -/
def ContainsLadder (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : (pathGraph 2 □ pathGraph (k + 1)) ↪g G,
    ∀ x w, G.Adj (f x) w → w ∉ Set.range f → (x.2 : ℕ) = 0 ∨ (x.2 : ℕ) = k

/-- **Unfolding `ContainsLadder`.** For a graph $G$ and a natural number $k$, $G$ contains a ladder
of length $k$ exactly when there is a graph embedding $f$ of the $2 \times (k + 1)$ grid graph
into $G$ such that every grid vertex $x$ with a neighbour outside the image of $f$ lies in the
column $0$ or $k$.

Source: derived here. -/
theorem containsLadder_iff (G : SimpleGraph V) (k : ℕ) :
    G.ContainsLadder k ↔ ∃ f : (pathGraph 2 □ pathGraph (k + 1)) ↪g G,
      ∀ x w, G.Adj (f x) w → w ∉ Set.range f → (x.2 : ℕ) = 0 ∨ (x.2 : ℕ) = k :=
  Iff.rfl

/-- **Attaching a ladder.** Let $R$ be a graph on a type $W$, let $N_{i,e} \subseteq W$ be sets of
its vertices for $i, e \in \{0, 1\}$, and let $k$ be a natural number. The graph
`attachLadder R N k` has the vertices $W \sqcup (\{0, 1\} \times \{0, \dots, k\})$, on the type
`W ⊕ (Fin 2 × Fin (k + 1))`. Its edges are those of $R$ on $W$, those of the ladder of length $k$
(the $2 \times (k + 1)$ grid graph `pathGraph 2 □ pathGraph (k + 1)`) on the grid vertices
$(i, j)$, and, for each row $i$, an edge from every $w \in N_{i,0}$ to the corner $(i, 0)$ at the
left end and from every $w \in N_{i,1}$ to the corner $(i, k)$ at the right end. Replacing $k$ by
$k' \ge k$ lengthens the ladder to length $k'$ and keeps $R$ and these attachments of the corners.

Source: introduced here, for the ladders of [S. Chaplick, S. Kelk, R. Meuwese, M. Mihalák and
G. Stamoulis, *Snakes and ladders: a treewidth story* (Section 2, p. 4)][chaplick2024snakes] and
their lengthening by inserted rungs (Fig. 2, p. 5) (not read; unverified). -/
def attachLadder (R : SimpleGraph W) (N : Fin 2 → Fin 2 → Set W) (k : ℕ) :
    SimpleGraph (W ⊕ (Fin 2 × Fin (k + 1))) :=
  (R ⊕g (pathGraph 2 □ pathGraph (k + 1))) ⊔
    fromRel fun a b => ∃ w x, a = Sum.inl w ∧ b = Sum.inr x ∧
      ((x.2 : ℕ) = 0 ∧ w ∈ N x.1 0 ∨ (x.2 : ℕ) = k ∧ w ∈ N x.1 1)

section

variable (R : SimpleGraph W) (N : Fin 2 → Fin 2 → Set W) (k : ℕ)

/-- **Adjacency of `attachLadder` on `R`.** For a graph $R$ on $W$, sets $N_{i,e} \subseteq W$ and a
natural number $k$, two vertices $w, w'$ of $W$ are adjacent in `attachLadder R N k` exactly when
they are adjacent in $R$.

Source: derived here. -/
theorem attachLadder_adj_inl_inl (w w' : W) :
    (attachLadder R N k).Adj (Sum.inl w) (Sum.inl w') ↔ R.Adj w w' := by
  simp [attachLadder]

/-- **Adjacency of `attachLadder` on the ladder.** For a graph $R$ on $W$, sets
$N_{i,e} \subseteq W$ and a natural number $k$, two grid vertices $x, y$ are adjacent in
`attachLadder R N k` exactly when they are adjacent in the $2 \times (k + 1)$ grid graph.

Source: derived here. -/
theorem attachLadder_adj_inr_inr (x y : Fin 2 × Fin (k + 1)) :
    (attachLadder R N k).Adj (Sum.inr x) (Sum.inr y) ↔
      (pathGraph 2 □ pathGraph (k + 1)).Adj x y := by
  simp [attachLadder]

/-- **Adjacency of `attachLadder` between `R` and the ladder.** For a graph $R$ on $W$, sets
$N_{i,e} \subseteq W$ and a natural number $k$, a vertex $w$ of $W$ and a grid vertex $x = (i, j)$
are adjacent in `attachLadder R N k` exactly when $j = 0$ and $w \in N_{i,0}$, or $j = k$ and
$w \in N_{i,1}$.

Source: derived here. -/
theorem attachLadder_adj_inl_inr (w : W) (x : Fin 2 × Fin (k + 1)) :
    (attachLadder R N k).Adj (Sum.inl w) (Sum.inr x) ↔
      ((x.2 : ℕ) = 0 ∧ w ∈ N x.1 0 ∨ (x.2 : ℕ) = k ∧ w ∈ N x.1 1) := by
  obtain ⟨i, j⟩ := x
  fin_cases i <;> simp [attachLadder]

/-- **Adjacency of `attachLadder` between the ladder and `R`.** For a graph $R$ on $W$, sets
$N_{i,e} \subseteq W$ and a natural number $k$, a grid vertex $x = (i, j)$ and a vertex $w$ of $W$
are adjacent in `attachLadder R N k` exactly when $j = 0$ and $w \in N_{i,0}$, or $j = k$ and
$w \in N_{i,1}$.

Source: derived here. -/
theorem attachLadder_adj_inr_inl (x : Fin 2 × Fin (k + 1)) (w : W) :
    (attachLadder R N k).Adj (Sum.inr x) (Sum.inl w) ↔
      ((x.2 : ℕ) = 0 ∧ w ∈ N x.1 0 ∨ (x.2 : ℕ) = k ∧ w ∈ N x.1 1) := by
  rw [adj_comm, attachLadder_adj_inl_inr]

/-- **An attached ladder is contained.** Let $R$ be a graph on a type $W$, let
$N_{i,e} \subseteq W$ be sets of its vertices for $i, e \in \{0, 1\}$, and let $k$ be a natural
number. Then `attachLadder R N k`, the graph made of $R$, the ladder of length $k$ (the
$2 \times (k + 1)$ grid graph), and edges from every $w \in N_{i,0}$ to the corner $(i, 0)$ and
from every $w \in N_{i,1}$ to the corner $(i, k)$, contains a ladder of length $k$.

Source: derived here. -/
theorem containsLadder_attachLadder : (attachLadder R N k).ContainsLadder k := by
  refine ⟨⟨Function.Embedding.inr, fun {x y} => attachLadder_adj_inr_inr R N k x y⟩, ?_⟩
  rintro x (w | y) h hw
  · rcases (attachLadder_adj_inr_inl R N k x w).1 h with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · exact absurd ⟨y, rfl⟩ hw

end

-- A ladder is carried along a graph isomorphism.
private theorem ContainsLadder.of_iso {V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {k : ℕ} (e : G ≃g G') (h : G.ContainsLadder k) : G'.ContainsLadder k := by
  obtain ⟨f, hcorner⟩ := h
  refine ⟨e.toEmbedding.comp f, fun x w hxw hw => ?_⟩
  refine hcorner x (e.symm w) ?_ fun ⟨y, hy⟩ => hw ⟨y, ?_⟩
  · simpa using (e.symm.map_adj_iff).2 hxw
  · simp [hy]

/-- **Graphs with a ladder are graphs with an attached ladder.** For a natural number $k$, a graph
$G$ contains a ladder of length $k$ (the $2 \times (k + 1)$ grid graph embeds in $G$ as an induced
subgraph in which only vertices of the columns $0$ and $k$ have neighbours outside the grid) if
and only if $G$ is isomorphic to `attachLadder R N k` for some graph $R$ on a type $W$ and some
sets $N_{i,e} \subseteq W$, $i, e \in \{0, 1\}$: the graph made of $R$, the grid, and edges from
every $w \in N_{i,0}$ to the corner $(i, 0)$ and from every $w \in N_{i,1}$ to the corner $(i, k)$.

Source: derived here. -/
theorem containsLadder_iff_exists_iso_attachLadder {G : SimpleGraph V} {k : ℕ} :
    G.ContainsLadder k ↔ ∃ (W : Type u) (R : SimpleGraph W) (N : Fin 2 → Fin 2 → Set W),
      Nonempty (G ≃g attachLadder R N k) := by
  constructor
  · rintro ⟨f, hcorner⟩
    classical
    -- The rest of the graph, and the neighbours outside the ladder of the four corners.
    let W' : Type u := ↥(Set.range f)ᶜ
    let R : SimpleGraph W' := G.induce (Set.range f)ᶜ
    let col : Fin 2 → Fin (k + 1) := fun e => if e = 0 then 0 else Fin.last k
    let N : Fin 2 → Fin 2 → Set W' := fun i e => {w | G.Adj (f (i, col e)) w}
    let ψ : W' ⊕ (Fin 2 × Fin (k + 1)) → V := Sum.elim Subtype.val f
    let φ : V → W' ⊕ (Fin 2 × Fin (k + 1)) := fun v =>
      if h : v ∈ Set.range f then Sum.inr h.choose else Sum.inl ⟨v, h⟩
    have hψφ : ∀ v, ψ (φ v) = v := fun v => by
      simp only [φ]
      split_ifs with h
      · exact h.choose_spec
      · rfl
    have hφψ : ∀ a, φ (ψ a) = a := by
      rintro (w | x)
      · change φ w.1 = Sum.inl w
        simp only [φ]
        split_ifs with h
        · exact absurd h w.2
        · rfl
      · change φ (f x) = Sum.inr x
        simp only [φ]
        split_ifs with h
        · exact congrArg Sum.inr (f.injective h.choose_spec)
        · exact absurd ⟨x, rfl⟩ h
    -- A corner of the ladder is the vertex of its row at the end given by its column.
    have hc₀ : col 0 = 0 := by simp [col]
    have hc₁ : col 1 = Fin.last k := by simp [col]
    have hcol₀ : ∀ x : Fin 2 × Fin (k + 1), (x.2 : ℕ) = 0 → (x.1, col 0) = x := fun x hx => by
      rw [hc₀]
      exact Prod.ext rfl (Fin.ext (by simpa using hx.symm))
    have hcol₁ : ∀ x : Fin 2 × Fin (k + 1), (x.2 : ℕ) = k → (x.1, col 1) = x := fun x hx => by
      rw [hc₁]
      exact Prod.ext rfl (Fin.ext (by simpa using hx.symm))
    have hcross : ∀ (w : W') (x : Fin 2 × Fin (k + 1)), G.Adj (f x) w ↔
        ((x.2 : ℕ) = 0 ∧ w ∈ N x.1 0 ∨ (x.2 : ℕ) = k ∧ w ∈ N x.1 1) := fun w x => by
      constructor
      · intro h
        rcases hcorner x w h fun hw => w.2 hw with h0 | hk
        · refine Or.inl ⟨h0, ?_⟩
          change G.Adj (f (x.1, col 0)) w
          rw [hcol₀ x h0]
          exact h
        · refine Or.inr ⟨hk, ?_⟩
          change G.Adj (f (x.1, col 1)) w
          rw [hcol₁ x hk]
          exact h
      · rintro (⟨h0, hw⟩ | ⟨hk, hw⟩)
        · change G.Adj (f (x.1, col 0)) w at hw
          rwa [hcol₀ x h0] at hw
        · change G.Adj (f (x.1, col 1)) w at hw
          rwa [hcol₁ x hk] at hw
    have hadj : ∀ a b, G.Adj (ψ a) (ψ b) ↔ (attachLadder R N k).Adj a b := by
      rintro (w | x) (w' | y)
      · simp [ψ, R, attachLadder_adj_inl_inl]
      · simp only [ψ, Sum.elim_inl, Sum.elim_inr, attachLadder_adj_inl_inr, adj_comm _ w.1]
        exact hcross w y
      · simp only [ψ, Sum.elim_inl, Sum.elim_inr, attachLadder_adj_inr_inl]
        exact hcross w' x
      · simp only [ψ, Sum.elim_inr, attachLadder_adj_inr_inr]
        exact f.map_adj_iff
    refine ⟨W', R, N, ⟨⟨⟨φ, ψ, hψφ, hφψ⟩, fun {u v} => ?_⟩⟩⟩
    change (attachLadder R N k).Adj (φ u) (φ v) ↔ G.Adj u v
    rw [← hadj, hψφ, hψφ]
  · rintro ⟨W, R, N, ⟨e⟩⟩
    exact (containsLadder_attachLadder R N k).of_iso e.symm

end SimpleGraph
