/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.DirectedCayley
public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Data.List.Chain
public import Mathlib.Order.WellFounded

/-!
# Bounded flow on a Cayley graph

Directed edges retain their source and generator. Only tree membership forgets orientation.
A flow replaces each edge by a finite walk with the same endpoints. Traversing an edge several
times contributes several steps to the length but does not change the dependency relation.

## Main declarations

* `MathlibExt.GroupTheory.CayleyFlow.Setup` fixes the generators and spanning tree.
* `MathlibExt.GroupTheory.CayleyFlow.bounded` requires a flow with one uniform length bound.
* `MathlibExt.GroupTheory.CayleyFlow.rules` describes reversal and the strict order on uses.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CayleyFlow

open MetaMathlibExt (directedCayleyGraph)
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted (IsSpanningTree)

/-- A group with a finite inverse-closed generating set omitting the identity and a fixed
spanning tree of its undirected Cayley graph. The group need not be finite. -/
structure Setup (G : Type*) [Group G] where
  /-- The edge labels. -/
  X : Finset G
  /-- The labels generate the group. -/
  generates : Subgroup.closure (X : Set G) = ⊤
  /-- The inverse of each label is a label. -/
  inverse : ∀ a ∈ X, a⁻¹ ∈ X
  /-- There are no identity labels. -/
  omitOne : (1 : G) ∉ X
  /-- The selected subgraph of `SimpleGraph.mulCayley`. -/
  T : (SimpleGraph.mulCayley (X : Set G)).Subgraph
  /-- The subgraph spans all vertices and is a tree, in the sense of `IsSpanningTree`. -/
  tree : IsSpanningTree T

variable {G : Type*} [Group G]

/-- A directed edge is a source vertex and a generator label. -/
abbrev Edge (S : Setup G) := G × ↥S.X

variable {S : Setup G}

/-- The endpoint of the edge labeled `a` from `g` is `g * a`, as in
`MetaMathlibExt.directedCayleyGraph`. -/
def target (e : Edge S) : G := e.1 * e.2.val

/-- Start at the old endpoint and follow the inverse label. -/
def rev (e : Edge S) : Edge S := (target e, ⟨e.2.val⁻¹, S.inverse _ e.2.property⟩)

/-- A tree edge has its underlying undirected edge in the fixed spanning tree. -/
def treeEdge (e : Edge S) : Prop := S.T.Adj e.1 (target e)

/-- A finite directed edge path from the source of `e` to its target. Consecutive directed
edges must meet in order. Vertices and edges may repeat. Since `e` is not a loop, its endpoints
cannot be joined by an empty list. -/
def path (e : Edge S) (l : List (Edge S)) : Prop :=
  l.IsChain (fun a b => target a = b.1) ∧ l.head?.map Prod.fst = some e.1 ∧
    l.getLast?.map target = some (target e)

/-- `uses φ a b` puts `a` below `b` when neither is a tree edge and `φ b` traverses `a` in
its given direction. Traversing only its reverse does not count. -/
def uses (φ : Edge S → List (Edge S)) (a b : Edge S) : Prop :=
  ¬treeEdge a ∧ ¬treeEdge b ∧ a ∈ φ b

/-- A flow assigns paths with the prescribed endpoints, assigns `[e]` to every tree edge `e`,
and has well-founded transitive closure of directed non-tree edge use. -/
def flow (φ : Edge S → List (Edge S)) : Prop :=
  (∀ e, path e (φ e)) ∧ (∀ e, treeEdge e → φ e = [e]) ∧ WellFounded (Relation.TransGen (uses φ))

/-- A bounded flow for the fixed spanning tree of a group with a finite inverse-closed
generating set omitting the identity is a `flow` whose path lengths have a single natural
number bound for all directed edges. Length counts repeated traversals.

Source: [S. Hermiller and C. Martínez-Pérez, *HNN extensions and stackable groups* (Groups,
Geometry, and Dynamics 12, 2018, 1123–1158, §1, conditions (F1), (F2d) and (F2r) before
Definition 1.1, and the opening convention of §2, pp. 1–2 and 5 of the authors'
copy)][hermiller2018hnn] (not read; unverified). -/
def bounded (φ : Edge S → List (Edge S)) : Prop := flow φ ∧ ∃ k : ℕ, ∀ e, (φ e).length ≤ k

/-- The labeled edges give precisely the arcs of `MetaMathlibExt.directedCayleyGraph`. Each
has distinct endpoints adjacent in the undirected graph by `SimpleGraph.mulCayley_adj'`. -/
lemma edges (S : Setup G) :
    (∀ x y, (directedCayleyGraph (S.X : Set G)).Adj x y ↔
      ∃ e : Edge S, e.1 = x ∧ target e = y) ∧
    ∀ e : Edge S, e.1 ≠ target e ∧ (SimpleGraph.mulCayley (S.X : Set G)).Adj e.1 (target e) := by
  constructor
  · intro x y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(x, ⟨a, ha⟩), rfl, rfl⟩
    · rintro ⟨e, rfl, rfl⟩
      exact ⟨e.2.val, e.2.property, rfl⟩
  · intro e
    have hn : e.1 ≠ target e := by
      intro he
      exact S.omitOne ((mul_eq_left.mp he.symm) ▸ e.2.property)
    exact ⟨hn, (SimpleGraph.mulCayley_adj' _ _ _).mpr ⟨hn, e.2.val, e.2.property, Or.inl rfl⟩⟩

/-- For the given generators and spanning tree, reversal exchanges endpoints, is involutive
and preserves tree membership by `SimpleGraph.Subgraph.Adj.symm`. Every edge is a singleton
path. The relation `uses` records directed occurrences between non-tree edges. A map is a flow
exactly when it satisfies the endpoint and tree rules and the transitive closure of `uses` is
irreflexive and transitive with no infinite descending chain. This uses `WellFounded.irrefl`,
`Relation.TransGen.trans` and `wellFounded_iff_isEmpty_descending_chain`. Boundedness means being
a flow with one uniform length bound. -/
lemma rules (S : Setup G) (φ : Edge S → List (Edge S)) :
    (∀ e : Edge S, (rev e).1 = target e ∧ target (rev e) = e.1 ∧ rev (rev e) = e ∧
      (treeEdge (rev e) ↔ treeEdge e)) ∧
    (∀ e : Edge S, path e [e]) ∧
    (∀ a b, uses φ a b ↔ ¬treeEdge a ∧ ¬treeEdge b ∧ a ∈ φ b) ∧
    (flow φ ↔ (∀ e, path e (φ e)) ∧ (∀ e, treeEdge e → φ e = [e]) ∧
      Std.Irrefl (Relation.TransGen (uses φ)) ∧
      (∀ a b c, Relation.TransGen (uses φ) a b → Relation.TransGen (uses φ) b c →
        Relation.TransGen (uses φ) a c) ∧
      ¬∃ f : ℕ → Edge S, ∀ n, Relation.TransGen (uses φ) (f (n + 1)) (f n)) ∧
    (bounded φ ↔ flow φ ∧ ∃ k : ℕ, ∀ e, (φ e).length ≤ k) := by
  have r (e : Edge S) : target (rev e) = e.1 := mul_inv_cancel_right _ _
  refine ⟨?_, fun e => by simp [path], fun _ _ => Iff.rfl, ?_, Iff.rfl⟩
  · intro e
    refine ⟨rfl, r e, Prod.ext (r e) (Subtype.ext (inv_inv _)), ?_⟩
    unfold treeEdge
    rw [r]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  · constructor
    · rintro ⟨hp, ht, hw⟩
      refine ⟨hp, ht, hw.irrefl, fun _ _ _ => Relation.TransGen.trans, ?_⟩
      rintro ⟨f, hf⟩
      exact (wellFounded_iff_isEmpty_descending_chain.mp hw).false ⟨f, hf⟩
    · rintro ⟨hp, ht, -, -, hn⟩
      exact ⟨hp, ht, wellFounded_iff_isEmpty_descending_chain.mpr
        ⟨fun f => hn ⟨f.val, f.property⟩⟩⟩

end MathlibExt.GroupTheory.CayleyFlow
