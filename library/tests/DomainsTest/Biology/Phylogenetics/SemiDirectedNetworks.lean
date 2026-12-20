/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.SemiDirectedNetworks
import Mathlib.Tactic.FinCases

/-!
# Tests for semi-directed phylogenetic networks

* `cherry`, the root `0` with the two leaves `1` and `2`, is a network with one root, and `0` is
  its only suppressed root. `edge`, one edge between two vertices, is the semi-deorientation of
  `cherry` and is a semi-directed network.
* The one-vertex mixed graph `point` is a semi-directed network.
* `parallel`, the root `0` with the children `1` and `2`, an arc from `1` to `2` and a leaf below
  each child, is a network with one root, and `0` is its only suppressed root. Its
  semi-deorientation has two arcs from `1` to `2`, and no mixed graph is its semi-deorientation.
* In the mixed graph `wedge` on three vertices, with the edge `{0, 1}` and the arcs `(0, 2)` and
  `(1, 2)`, the cycle `[0, 2, 1]` has a sink, and the arc `(0, 2)` is a `∧`-path between `0` and
  `2`.
-/

section

open Domains.Biology.Phylogenetics.SemiDirectedNetworks
open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts (inDegree)
open Digraph.SecondNeighborhood (outDegree)

namespace DomainsTest.Biology.Phylogenetics.SemiDirectedNetworks

/-! ### The cherry -/

-- The same digraph as the private `cherry` of
-- `DomainsTest/Biology/Phylogenetics/FairProportionExtinction.lean` and as
-- `MathlibExtTest.Combinatorics.Branching.fork3`.
/-- The cherry: the root `0` with the two children `1` and `2`. -/
def cherry : Digraph (Fin 3) where
  Adj a b := a = 0 ∧ b ≠ 0

instance instDecidableRelCherryAdj : DecidableRel cherry.Adj := fun a b ↦
  inferInstanceAs (Decidable (a = 0 ∧ b ≠ 0))

theorem inDegree_cherry (v : Fin 3) : inDegree cherry v = if v = 0 then 0 else 1 := by
  unfold inDegree
  rw [Nat.card_eq_fintype_card]
  fin_cases v <;> decide

theorem outDegree_cherry (v : Fin 3) : outDegree cherry v = if v = 0 then 2 else 0 := by
  unfold outDegree Digraph.SecondNeighborhood.outNeighborhood
  rw [Set.ncard_eq_toFinset_card']
  fin_cases v <;> decide

theorem isSuppressedRoot_cherry (ρ : Fin 3) : IsSuppressedRoot cherry ρ ↔ ρ = 0 := by
  unfold IsSuppressedRoot
  constructor
  · rintro ⟨h, -, -⟩
    rw [inDegree_cherry] at h
    by_contra hρ
    simp [hρ] at h
  · rintro rfl
    refine ⟨by rw [inDegree_cherry]; rfl, by rw [outDegree_cherry]; rfl, 1, ⟨rfl, by decide⟩, ?_⟩
    rw [inDegree_cherry]
    rfl

/-- The cherry is a network with one root. -/
theorem isNetwork_cherry : IsNetwork cherry 1 := by
  refine ⟨fun v h ↦ ?_, fun v hv ↦ ?_, fun v ↦ ?_, ?_⟩
  · obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
    obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.mp h
    exact hb.2 hc.1
  · rw [inDegree_cherry] at hv ⊢
    rw [outDegree_cherry]
    split_ifs <;> simp_all
  · rw [inDegree_cherry, outDegree_cherry]
    split_ifs <;> simp
  · have : {v // inDegree cherry v = 0} ≃ {v : Fin 3 // v = 0} :=
      Equiv.subtypeEquivRight fun v ↦ by rw [inDegree_cherry]; split_ifs <;> simp_all
    rw [Nat.card_congr this, Nat.card_unique]

/-- One edge between two vertices. -/
def edge : MixedGraph (Fin 2) where
  edges := ⊤
  arcs := ⊥
  isOriented _ _ h := h.elim
  not_edges_adj_of_arcs_adj _ _ h := h.elim

/-- The edge is the semi-deorientation of the cherry. -/
theorem edge_isSemiDeorientation_cherry : edge.IsSemiDeorientation cherry := by
  refine ⟨Fin.succ, Fin.succ_injective _, fun w ↦ ?_, fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
  · rw [isSuppressedRoot_cherry]
    exact ⟨by rintro ⟨x, rfl⟩; exact Fin.succ_ne_zero x, fun h ↦ ⟨w.pred h, Fin.succ_pred w h⟩⟩
  · have hc : {ρ // IsSuppressedRoot cherry ρ ∧ cherry.Adj ρ x.succ ∧ cherry.Adj ρ y.succ ∧
        inDegree cherry x.succ = 1 ∧ inDegree cherry y.succ = 1} ≃ {ρ : Fin 3 // ρ = 0} :=
      Equiv.subtypeEquivRight fun ρ ↦ by
        simp only [isSuppressedRoot_cherry, inDegree_cherry, Fin.succ_ne_zero, ite_false,
          and_true]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨h, Fin.succ_ne_zero x⟩, ⟨h, Fin.succ_ne_zero y⟩⟩⟩
    rw [semiDeorientationEdgeCount, Nat.card_congr hc, Nat.card_unique]
    have hx : ¬ cherry.Adj x.succ y.succ := fun h ↦ Fin.succ_ne_zero x h.1
    have hy : ¬ cherry.Adj y.succ x.succ := fun h ↦ Fin.succ_ne_zero y h.1
    simp [hx, hy, edge, hxy]
  · have hc : IsEmpty {ρ // IsSuppressedRoot cherry ρ ∧ cherry.Adj ρ x.succ ∧
        cherry.Adj ρ y.succ ∧ inDegree cherry x.succ = 1 ∧ inDegree cherry y.succ ≠ 1} :=
      ⟨fun ρ ↦ ρ.2.2.2.2.2 (by rw [inDegree_cherry]; simp)⟩
    rw [semiDeorientationArcCount, Nat.card_of_isEmpty]
    have hx : ¬ cherry.Adj x.succ y.succ := fun h ↦ Fin.succ_ne_zero x h.1
    simp [hx, edge]

/-- One edge between two vertices is a semi-directed network. -/
theorem edge_isSemiDirected : edge.IsSemiDirected :=
  ⟨Fin 3, inferInstance, cherry, isNetwork_cherry, edge_isSemiDeorientation_cherry⟩

/-! ### One vertex -/

/-- The one-vertex mixed graph. -/
def point : MixedGraph Unit where
  edges := ⊥
  arcs := ⊥
  isOriented _ _ h := h.elim
  not_edges_adj_of_arcs_adj _ _ h := h.elim

/-- The one-vertex mixed graph is a semi-directed network. -/
theorem point_isSemiDirected : point.IsSemiDirected := by
  -- `point` is the semi-deorientation of the one-vertex network, which has one root
  have hin : ∀ v, inDegree (⊥ : Digraph Unit) v = 0 := fun v ↦ by
    unfold inDegree
    simp
  have hsup : ∀ w, ¬ IsSuppressedRoot (⊥ : Digraph Unit) w := fun w h ↦ by
    obtain ⟨-, -, c, hc, -⟩ := h
    exact hc
  refine ⟨Unit, inferInstance, ⊥, ⟨fun v h ↦ ?_, fun v h ↦ absurd (hin v) h, fun v ↦ .inl (hin v),
    ?_⟩, id, fun _ _ h ↦ h, fun w ↦ ⟨fun _ ↦ hsup w, fun _ ↦ ⟨w, rfl⟩⟩, fun x y hxy ↦
    absurd (Subsingleton.elim x y) hxy, fun x y ↦ ?_⟩
  · obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
    exact hc
  · simp [hin]
  · have hc : IsEmpty {ρ // IsSuppressedRoot (⊥ : Digraph Unit) ρ ∧ (⊥ : Digraph Unit).Adj ρ x ∧
        (⊥ : Digraph Unit).Adj ρ y ∧ inDegree (⊥ : Digraph Unit) x = 1 ∧
        inDegree (⊥ : Digraph Unit) y ≠ 1} :=
      ⟨fun ρ ↦ hsup ρ.1 ρ.2.1⟩
    rw [semiDeorientationArcCount, Nat.card_of_isEmpty]
    simp [point]

/-! ### Parallel links -/

/-- The root `0` with the children `1` and `2`, the arc from `1` to `2`, the leaf `3` below `1` and
the leaf `4` below `2`. -/
def parallel : Digraph (Fin 5) where
  Adj a b := (a, b) ∈ [(0, 1), (0, 2), (1, 2), (1, 3), (2, 4)]

instance instDecidableRelParallelAdj : DecidableRel parallel.Adj := fun a b ↦
  inferInstanceAs
    (Decidable ((a, b) ∈ [((0 : Fin 5), (1 : Fin 5)), (0, 2), (1, 2), (1, 3), (2, 4)]))

theorem inDegree_parallel (v : Fin 5) :
    inDegree parallel v = if v = 0 then 0 else if v = 2 then 2 else 1 := by
  unfold inDegree
  rw [Nat.card_eq_fintype_card]
  fin_cases v <;> decide

theorem outDegree_parallel (v : Fin 5) :
    outDegree parallel v = if v = 0 ∨ v = 1 then 2 else if v = 2 then 1 else 0 := by
  unfold outDegree Digraph.SecondNeighborhood.outNeighborhood
  rw [Set.ncard_eq_toFinset_card']
  fin_cases v <;> decide

theorem isSuppressedRoot_parallel (ρ : Fin 5) : IsSuppressedRoot parallel ρ ↔ ρ = 0 := by
  unfold IsSuppressedRoot
  constructor
  · rintro ⟨h, -, -⟩
    rw [inDegree_parallel] at h
    by_contra hρ
    split_ifs at h
  · rintro rfl
    refine ⟨by rw [inDegree_parallel]; rfl, by rw [outDegree_parallel]; rfl, 1, by decide, ?_⟩
    rw [inDegree_parallel]
    rfl

/-- `parallel` is a network with one root. -/
theorem isNetwork_parallel : IsNetwork parallel 1 := by
  have hlt : ∀ a b, parallel.Adj a b → a < b := by decide
  have key : ∀ {a b}, Relation.TransGen parallel.Adj a b → a < b := by
    intro a b hab
    induction hab with
    | single h => exact hlt _ _ h
    | tail _ h ih => exact ih.trans (hlt _ _ h)
  refine ⟨fun v h ↦ lt_irrefl v (key h), fun v hv ↦ ?_, fun v ↦ ?_, ?_⟩
  · rw [inDegree_parallel] at hv ⊢
    rw [outDegree_parallel]
    fin_cases v <;> simp_all
  · rw [inDegree_parallel, outDegree_parallel]
    fin_cases v <;> simp
  · have : {v // inDegree parallel v = 0} ≃ {v : Fin 5 // v = 0} :=
      Equiv.subtypeEquivRight fun v ↦ by rw [inDegree_parallel]; split_ifs <;> simp_all
    rw [Nat.card_congr this, Nat.card_unique]

/-- The semi-deorientation of `parallel` has two arcs from `1` to `2`, counted with multiplicity. -/
theorem semiDeorientationArcCount_parallel : semiDeorientationArcCount parallel 1 2 = 2 := by
  -- the arc of `parallel`, which enters a vertex of in-degree `2`, and the arc that replaces
  -- the root
  have hc : {ρ // IsSuppressedRoot parallel ρ ∧ parallel.Adj ρ 1 ∧ parallel.Adj ρ 2 ∧
      inDegree parallel 1 = 1 ∧ inDegree parallel 2 ≠ 1} ≃ {ρ : Fin 5 // ρ = 0} :=
    Equiv.subtypeEquivRight fun ρ ↦ by
      rw [isSuppressedRoot_parallel, inDegree_parallel, inDegree_parallel]
      constructor
      · exact fun h ↦ h.1
      · rintro rfl
        exact ⟨rfl, by decide, by decide, by decide, by decide⟩
  rw [semiDeorientationArcCount, Nat.card_congr hc, Nat.card_unique, inDegree_parallel]
  have : parallel.Adj 1 2 := by decide
  simp [this]

/-- No mixed graph is the semi-deorientation of `parallel`. -/
theorem not_isSemiDeorientation_parallel {V : Type*} (G : MixedGraph V) :
    ¬ G.IsSemiDeorientation parallel := by
  rintro ⟨f, -, hrange, -, harc⟩
  obtain ⟨x, hx⟩ := (hrange 1).2 (by rw [isSuppressedRoot_parallel]; decide)
  obtain ⟨y, hy⟩ := (hrange 2).2 (by rw [isSuppressedRoot_parallel]; decide)
  have h := harc x y
  rw [hx, hy, semiDeorientationArcCount_parallel] at h
  split_ifs at h
  omega

/-! ### A cycle with a sink -/

/-- The edge `{0, 1}` and the arcs `(0, 2)` and `(1, 2)`. -/
def wedge : MixedGraph (Fin 3) where
  edges := SimpleGraph.fromRel fun a b ↦ a = 0 ∧ b = 1
  arcs := ⟨fun a b ↦ a ≠ 2 ∧ b = 2⟩
  isOriented _ _ h h' := h'.1 h.2
  not_edges_adj_of_arcs_adj _ _ h h' := by
    simp only [SimpleGraph.fromRel_adj] at h'
    obtain ⟨-, ⟨-, h₂⟩ | ⟨h₁, -⟩⟩ := h'
    · exact absurd (h.2.symm.trans h₂) (by decide)
    · exact absurd (h.2.symm.trans h₁) (by decide)

/-- The three vertices of `wedge` form a cycle. -/
theorem wedge_isCycle : wedge.IsCycle [0, 2, 1] := by
  refine ⟨by decide, by decide, ?_⟩
  simp [MixedGraph.Adj, wedge]

/-- The cycle `[0, 2, 1]` of `wedge` has a sink. -/
theorem wedge_hasSink : wedge.HasSink [0, 2, 1] :=
  -- the witness is the vertex `2`, which both arcs enter
  ⟨0, 0, 2, 1, [], rfl, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩

/-- The arc `(0, 2)` is a `∧`-path between `0` and `2`. -/
theorem wedge_isWedgePath : wedge.IsWedgePath 0 2 [0, 2] := by
  refine ⟨by decide, rfl, rfl, 0, by decide, by simp, ?_⟩
  simp [MixedGraph.SemiAdj, wedge]

end DomainsTest.Biology.Phylogenetics.SemiDirectedNetworks

end
