/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.CutsRespectingSpanningTreeDefs
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The tree-cut characterization

The characterization of the cuts of a finite graph by the edges of a spanning tree that they cross
(`treeCut_characterization_of_spanningTree`), and its statement for a connected graph given by a
valid multigraph state (`treeCut_characterization`).
-/

namespace MathlibExt.ComputerScience.CutsRespectingSpanningTreeWanted

open Cslib.Algorithms.Lean.Karger SimpleGraph

variable {V : Type*}

-- A vertex reachable from `a` is still reachable from `a` or from `b` once `s(a, b)` is deleted.
private theorem reachable_deleteEdges_or {H : SimpleGraph V} {a b v : V} (h : H.Reachable a v) :
    (H.deleteEdges {s(a, b)}).Reachable a v ∨ (H.deleteEdges {s(a, b)}).Reachable b v := by
  by_contra hn
  obtain ⟨p⟩ := h
  obtain ⟨d, -, hd, hd'⟩ := p.exists_boundary_dart
    {w | (H.deleteEdges {s(a, b)}).Reachable a w ∨ (H.deleteEdges {s(a, b)}).Reachable b w}
    (Or.inl .rfl) hn
  apply hd'
  by_cases he : s(d.fst, d.snd) = s(a, b)
  · rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inr (h ▸ .rfl)
    · exact Or.inl (h ▸ .rfl)
  · have hadj : (H.deleteEdges {s(a, b)}).Adj d.fst d.snd :=
      (deleteEdges_adj ..).mpr ⟨d.adj, he⟩
    rcases hd with h | h
    · exact Or.inl (h.trans hadj.reachable)
    · exact Or.inr (h.trans hadj.reachable)

/-- **Cuts are determined by the spanning-tree edges they cross.** Let $V$ be a finite type, let
$G$ be a simple graph on $V$, and let $T$ be a spanning tree of $G$: a subgraph of $G$ that
contains every vertex and is a tree. Let a multigraph state be given whose vertex list contains
every vertex (its edge list plays no role here). A cut is a function $X$ from $V$ to the Booleans
that is true at some vertex of the state and false at some vertex of the state. The tree boundary
of $X$ is the set of edges of $T$ whose two endpoints get different values under $X$, and the
complement of $X$ is the function $v \mapsto \lnot X(v)$. Then the following hold.

* Every cut has a nonempty tree boundary.
* Two cuts $X$ and $Y$ have the same tree boundary exactly when $X = Y$ or $X$ is the complement
  of $Y$.
* For every set $F$ of one or two edges of $T$ there is a cut $X$ whose tree boundary is $F$;
  every cut with tree boundary $F$ is $X$ or its complement. Moreover, the set of vertices where
  $X$ is true is the vertex set of a connected component $C$ of the graph on $V$ whose edges are
  the edges of $T$ not in $F$, and every edge of $F$ joins a vertex of $C$ to a vertex outside
  $C$. For two edges, $C$ is the middle component, the one that both edges leave.

When $V$ has fewer than two vertices there are no cuts and $T$ has no edges, so the statements
hold vacuously.

Source: derived here. -/
public theorem treeCut_characterization_of_spanningTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} (T : G.Subgraph)
    (hspanning : MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.IsSpanningTree T)
    (st : State V) (hverts : ∀ v : V, v ∈ st.verts) :
    (∀ X : V → Bool, IsCut st X → (boundary T.spanningCoe X).Nonempty) ∧
    (∀ X Y : V → Bool, IsCut st X → IsCut st Y →
      (boundary T.spanningCoe X = boundary T.spanningCoe Y ↔
        X = Y ∨ X = fun v => !(Y v))) ∧
    (∀ F : Finset (Sym2 V), (↑F : Set (Sym2 V)) ⊆ T.edgeSet →
      (F.card = 1 ∨ F.card = 2) →
      ∃ X : V → Bool, IsCut st X ∧ boundary T.spanningCoe X = F ∧
        (∀ Y : V → Bool, IsCut st Y → boundary T.spanningCoe Y = F →
          Y = X ∨ Y = fun v => !(X v)) ∧
        ∃ C : (T.spanningCoe.deleteEdges (↑F : Set (Sym2 V))).ConnectedComponent,
          {v : V | X v = true} = C.supp ∧
          ∀ e ∈ F, ∃ u ∈ C.supp, ∃ v : V, v ∉ C.supp ∧ e = s(u, v)) := by
  classical
  set H := T.spanningCoe
  have hT : H.IsTree :=
    (Iso.isTree_iff (T.spanningCoeEquivCoeOfSpanning hspanning.1)).mpr hspanning.2
  have hbridge : ∀ {a b : V}, H.Adj a b → ¬(H.deleteEdges {s(a, b)}).Reachable a b := fun h =>
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic h)
  -- Equal tree boundaries: `X` and `Y` change together along tree edges.
  have hunique : ∀ X Y : V → Bool, boundary H X = boundary H Y → X = Y ∨ X = fun v => !(Y v) := by
    intro X Y hXY
    have hstep : ∀ u v, H.Adj u v → xor (X u) (Y u) = xor (X v) (Y v) := by
      intro u v huv
      have h := congrArg (s(u, v) ∈ ·) hXY
      simp only [mem_boundary, huv, true_and, eq_iff_iff] at h
      cases hXu : X u <;> cases hXv : X v <;> cases hYu : Y u <;> cases hYv : Y v <;> simp_all
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
    · exact Or.inl (funext fun v => (IsEmpty.false v).elim)
    have hconst : ∀ v, xor (X v) (Y v) = xor (X v₀) (Y v₀) := by
      intro v
      by_contra hv
      obtain ⟨p⟩ := hT.connected.preconnected v₀ v
      obtain ⟨d, -, hd, hd'⟩ :=
        p.exists_boundary_dart {w | xor (X w) (Y w) = xor (X v₀) (Y v₀)} rfl hv
      exact hd' ((hstep _ _ d.adj).symm.trans hd)
    cases h₀ : xor (X v₀) (Y v₀)
    · refine Or.inl (funext fun v => ?_)
      have := hconst v
      rw [h₀] at this
      cases hX : X v <;> cases hY : Y v <;> simp_all
    · refine Or.inr (funext fun v => ?_)
      have := hconst v
      rw [h₀] at this
      cases hX : X v <;> cases hY : Y v <;> simp_all
  refine ⟨?_, fun X Y _ _ => ⟨hunique X Y, ?_⟩, ?_⟩
  -- A nontrivial cut crosses a tree edge on a tree walk from a `true` vertex to a `false` one.
  · rintro X ⟨⟨u, -, hu⟩, ⟨w, -, hw⟩⟩
    obtain ⟨p⟩ := hT.connected.preconnected u w
    obtain ⟨d, -, hd, hd'⟩ := p.exists_boundary_dart {v | X v = true} hu (by simp [hw])
    refine ⟨s(d.fst, d.snd), (mem_boundary H X _ _).mpr ⟨d.adj, ?_⟩⟩
    simp only [Set.mem_ofPred_eq] at hd hd'
    rw [hd]
    exact fun h => hd' h.symm
  · rintro (rfl | rfl)
    · rfl
    · refine Finset.ext fun e => Sym2.ind (fun u v => ?_) e
      simp [mem_boundary]
  · intro F hF hcard
    have hFH : ∀ {u v : V}, s(u, v) ∈ F → H.Adj u v := fun h => hF h
    -- A component of `H` minus `F` that every edge of `F` leaves gives the cut.
    suffices hC : ∃ C : (H.deleteEdges (↑F : Set (Sym2 V))).ConnectedComponent,
        ∀ e ∈ F, ∃ u ∈ C.supp, ∃ v : V, v ∉ C.supp ∧ e = s(u, v) by
      obtain ⟨C, hinc⟩ := hC
      have hX : boundary H (fun v => decide (v ∈ C.supp)) = F := by
        refine Finset.ext fun e => Sym2.ind (fun u v => ?_) e
        rw [mem_boundary]
        constructor
        · rintro ⟨huv, hne⟩
          by_contra he
          have hadj : (H.deleteEdges (↑F : Set (Sym2 V))).Adj u v :=
            (deleteEdges_adj ..).mpr ⟨huv, by simpa using he⟩
          exact hne (by simp only [C.mem_supp_congr_adj hadj])
        · intro he
          obtain ⟨x, hx, y, hy, hxy⟩ := hinc _ he
          refine ⟨hFH he, ?_⟩
          rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hx, hy]
          · simp [hx, hy]
      obtain ⟨e, he⟩ : F.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx, y, hy, -⟩ := hinc e he
      refine ⟨fun v => decide (v ∈ C.supp),
        ⟨⟨x, hverts x, by simp [hx]⟩, ⟨y, hverts y, by simp [hy]⟩⟩, hX,
        fun Y _ hY => hunique Y _ (hY.trans hX.symm), C, by ext v; simp, hinc⟩
    rcases hcard with h1 | h2
    · -- One tree edge: the component of one endpoint after deleting it.
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
      induction e using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := hFH (Finset.mem_singleton_self _)
        refine ⟨(H.deleteEdges (↑({s(a, b)} : Finset (Sym2 V)) : Set (Sym2 V))).connectedComponentMk
          a, fun e he => ⟨a, rfl, b, fun hb => hbridge hab ?_, Finset.mem_singleton.mp he⟩⟩
        rw [Finset.coe_singleton] at hb
        exact (ConnectedComponent.exact hb).symm
    · -- Two tree edges: the middle component.
      obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
      induction e₁ using Sym2.ind with
      | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
      have h₁ : H.Adj x₁ y₁ := hFH (by simp)
      have h₂ : H.Adj x₂ y₂ := hFH (by simp)
      -- Once the edges are oriented so that `b₁` and `a₂` are joined avoiding each edge, the
      -- component of `b₁` is the middle one.
      have hkey : ∀ {a₁ b₁ a₂ b₂ : V}, s(a₁, b₁) = s(x₁, y₁) → s(a₂, b₂) = s(x₂, y₂) →
          (H.deleteEdges {s(x₁, y₁)}).Reachable b₁ a₂ →
          (H.deleteEdges {s(x₂, y₂)}).Reachable a₂ b₁ →
          ∃ C : (H.deleteEdges
              (↑({s(x₁, y₁), s(x₂, y₂)} : Finset (Sym2 V)) : Set (Sym2 V))).ConnectedComponent,
            ∀ e ∈ ({s(x₁, y₁), s(x₂, y₂)} : Finset (Sym2 V)),
              ∃ u ∈ C.supp, ∃ v : V, v ∉ C.supp ∧ e = s(u, v) := by
        intro a₁ b₁ a₂ b₂ he₁ he₂ hi hii
        have ha₁ : H.Adj a₁ b₁ := by rw [← H.mem_edgeSet, he₁]; exact h₁
        have ha₂ : H.Adj a₂ b₂ := by rw [← H.mem_edgeSet, he₂]; exact h₂
        rw [← he₁, ← he₂] at *
        rw [Finset.coe_insert, Finset.coe_singleton]
        set K := H.deleteEdges {s(a₁, b₁), s(a₂, b₂)}
        have hK₁ : K ≤ H.deleteEdges {s(a₁, b₁)} := deleteEdges_anti (by simp)
        have hK₂ : K ≤ H.deleteEdges {s(a₂, b₂)} := deleteEdges_anti (by simp)
        -- `a₂` still reaches `b₁`: otherwise `b₂` reaches `b₁`, so `a₂` reaches `b₂` without
        -- `s(a₂, b₂)`.
        have hmid : K.Reachable a₂ b₁ := by
          rcases reachable_deleteEdges_or (b := b₂) hi.symm with h | h
          · rwa [deleteEdges_deleteEdges, Set.singleton_union] at h
          · rw [deleteEdges_deleteEdges, Set.singleton_union] at h
            exact absurd (hii.trans (h.mono hK₂).symm) (hbridge ha₂)
        refine ⟨K.connectedComponentMk b₁, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | he
        · refine ⟨b₁, rfl, a₁, fun ha => hbridge ha₁ ?_, Sym2.eq_swap⟩
          exact ((ConnectedComponent.exact ha).mono hK₁)
        · rw [Finset.mem_singleton] at he
          subst he
          refine ⟨a₂, ConnectedComponent.sound hmid, b₂, fun hb => hbridge ha₂ ?_, rfl⟩
          exact (hmid.trans (ConnectedComponent.exact hb).symm).mono hK₂
      have h₁' : (H.deleteEdges {s(x₁, y₁)}).Adj x₂ y₂ :=
        (deleteEdges_adj ..).mpr ⟨h₂, fun h => hne (Set.mem_singleton_iff.mp h).symm⟩
      -- Orient `s(x₁, y₁)` towards the side holding `s(x₂, y₂)`, then `s(x₂, y₂)` towards the
      -- side holding that endpoint.
      rcases reachable_deleteEdges_or (b := y₁) (hT.connected.preconnected x₁ x₂) with hx | hy
      · rcases reachable_deleteEdges_or (b := y₂) (hT.connected.preconnected x₂ x₁) with hx' | hy'
        · exact hkey Sym2.eq_swap rfl hx hx'
        · exact hkey Sym2.eq_swap Sym2.eq_swap (hx.trans h₁'.reachable) hy'
      · rcases reachable_deleteEdges_or (b := y₂) (hT.connected.preconnected x₂ y₁) with hx' | hy'
        · exact hkey rfl rfl hy hx'
        · exact hkey rfl Sym2.eq_swap (hy.trans h₁'.reachable) hy'

-- The proof is `treeCut_characterization_of_spanningTree`, which does not need the
-- `[DecidableEq V]`, `hconnected`, `hvalid` and `hedges` binders of the stated characterization.
/-- In a finite connected undirected graph, a cut is determined up to complementation by
its crossing spanning-tree edges, and every nontrivial cut crosses at least one tree edge.
Every set of one or two tree edges determines exactly one cut up to complementation.
A representative is a component after deleting those edges, incident to every deleted edge:
for one edge this is a component of its deletion; for two edges this is the middle component.
`KRespects` and `IsMinimumTwoRespectingCutWeight` give the associated respect bound and
weighted optimization problem.

Finiteness and nonnegative real edge weights in the optimization definition follow the
finite weighted-graph setting of the sources. The valid multigraph state lists all vertices
and has exactly the graph's undirected edge support; repeated or reversed entries do not
change `IsCut`. No existence of a minimum is asserted for a graph with no nontrivial cuts.

Sources: David R. Karger, "Minimum Cuts in Near-Linear Time", JACM (2000),
https://arxiv.org/abs/cs/9812007; Pawel Gawrychowski, Shay Mozes, and Oren Weimann,
"Minimum Cut in O(m log^2 n) Time", ICALP (2020), https://arxiv.org/abs/1911.01145. -/
public theorem treeCut_characterization {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconnected : G.Connected) (T : G.Subgraph)
    (hspanning : MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.IsSpanningTree T)
    (st : State V) (hvalid : st.Valid) (hverts : ∀ v : V, v ∈ st.verts)
    (hedges : ∀ u v : V, G.Adj u v ↔ (u, v) ∈ st.edges ∨ (v, u) ∈ st.edges) :
    (∀ X : V → Bool, IsCut st X → (boundary T.spanningCoe X).Nonempty) ∧
    (∀ X Y : V → Bool, IsCut st X → IsCut st Y →
      (boundary T.spanningCoe X = boundary T.spanningCoe Y ↔
        X = Y ∨ X = fun v => !(Y v))) ∧
    (∀ F : Finset (Sym2 V), (↑F : Set (Sym2 V)) ⊆ T.edgeSet →
      (F.card = 1 ∨ F.card = 2) →
      ∃ X : V → Bool, IsCut st X ∧ boundary T.spanningCoe X = F ∧
        (∀ Y : V → Bool, IsCut st Y → boundary T.spanningCoe Y = F →
          Y = X ∨ Y = fun v => !(X v)) ∧
        ∃ C : (T.spanningCoe.deleteEdges (↑F : Set (Sym2 V))).ConnectedComponent,
          {v : V | X v = true} = C.supp ∧
          ∀ e ∈ F, ∃ u ∈ C.supp, ∃ v : V, v ∉ C.supp ∧ e = s(u, v)) := by
  have _ := hconnected
  have _ := hvalid
  have _ := hedges
  exact treeCut_characterization_of_spanningTree T hspanning st hverts

end MathlibExt.ComputerScience.CutsRespectingSpanningTreeWanted
