/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.MinimumOutgoingEdge
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.NNReal.Basic
import CSLibExt.Algorithms.Lean.Approximation.MetricTSPMatching
import Mathlib.Basic.Finite.Sigma
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Dedup

/-! # Terminal spanning trees and Steiner trees

The ambient complete graph has a nonnegative symmetric cost for each edge. Set
self-costs to zero to extend these costs to all vertex pairs. A terminal minimum
spanning tree uses only the terminals. A Steiner tree may use other vertices of
the same ambient type, and its edges use the same costs.

## References

* Williamson and Shmoys, *The Design of Approximation Algorithms*, Exercise 2.5(a), p. 59.
* The unordered-edge sum follows the Euclidean specialization in `MathlibExt.Geometry.SteinerRatio`,
  without assuming a Euclidean space. Terminal trees use the library's `IsMinimumSpanningTree`
  on the complete graph of terminals.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Approximation.TerminalSteinerMST

open scoped BigOperators NNReal
open SimpleGraph
open Cslib.Algorithms.Lean.MinimumSpanningTree (IsMinimumSpanningTree isMinimumSpanningTree_iff)

/-- Nonnegative symmetric costs on a complete graph, extended by zero on the diagonal.
The approximation statement additionally assumes the triangle inequality. -/
structure Costs (V : Type*) where
  weight : V → V → ℝ≥0
  symmetric : ∀ x y, weight x y = weight y x
  weight_self : ∀ x, weight x x = 0

namespace Costs

variable {V : Type*} (d : Costs V)

/-- The cost of an unordered edge, independent of its orientation. -/
def edgeCost (e : Sym2 V) : ℝ≥0 := Sym2.lift ⟨d.weight, d.symmetric⟩ e

@[simp] theorem edgeCost_mk (x y : V) : d.edgeCost s(x, y) = d.weight x y := rfl

/-- The cost of a graph on a finite subset of vertices, counting each edge once. -/
noncomputable def graphCost {S : Finset V} (G : SimpleGraph S) : ℝ≥0 := by
  classical
  exact ∑ e ∈ G.edgeFinset, d.edgeCost (e.map Subtype.val)

/-- The ambient costs, restricted to edges of the complete graph on `S` and cast to reals. -/
def completeEdgeWeight (S : Finset V) (e : (⊤ : SimpleGraph S).edgeSet) : ℝ :=
  d.edgeCost (e.val.map Subtype.val)

/-- A graph on `S` is a minimum spanning tree of the complete graph on `S` with the weights
`completeEdgeWeight` if and only if it is a tree whose `graphCost` is at most that of every tree
on `S`. -/
theorem isMinimumSpanningTree_iff_graphCost {S : Finset V} {T : SimpleGraph S} :
    IsMinimumSpanningTree (d.completeEdgeWeight S) T ↔
      T.IsTree ∧ ∀ U : SimpleGraph S, U.IsTree → d.graphCost T ≤ d.graphCost U := by
  classical
  have hcost (G : SimpleGraph S) :
      (∑ e ∈ (Set.toFinite G.edgeSet).toFinset,
        Function.extend Subtype.val (d.completeEdgeWeight S) (fun _ ↦ 0) e) =
          (d.graphCost G : ℝ) := by
    have hs : (Set.toFinite G.edgeSet).toFinset = G.edgeFinset := by
      ext e
      simp [mem_edgeFinset]
    rw [hs, graphCost, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    let e' : (⊤ : SimpleGraph S).edgeSet :=
      ⟨e, edgeSet_mono (show G ≤ ⊤ from le_top) (mem_edgeFinset.mp he)⟩
    change Function.extend Subtype.val (d.completeEdgeWeight S) (fun _ ↦ 0) e'.val = _
    exact Subtype.val_injective.extend_apply _ _ e'
  rw [isMinimumSpanningTree_iff]
  simp only [hcost, NNReal.coe_le_coe, le_top, true_and, true_implies]

/-- A minimum-cost tree connecting the terminals, with any finite choice of
additional ambient vertices allowed. -/
def IsMinimumSteinerTree (R : Finset V) {S : Finset V} (T : SimpleGraph S) : Prop :=
  R ⊆ S ∧ T.IsTree ∧
    ∀ (W : Finset V) (U : SimpleGraph W), R ⊆ W → U.IsTree → d.graphCost T ≤ d.graphCost U

open Cslib.Algorithms.Lean.MetricTSP (pathFrom pathFrom_append tourCost tourCost_rotate
  tourCost_le_tourCost_of_sublist)

private theorem exists_minimumTrees [Finite V] (R : Finset V) (hR : R.Nonempty) :
    (∃ T : SimpleGraph R, IsMinimumSpanningTree (d.completeEdgeWeight R) T) ∧
    (∃ (S : Finset V) (U : SimpleGraph S), d.IsMinimumSteinerTree R U) := by
  classical
  obtain ⟨r, hr⟩ := hR
  let T₀ : SimpleGraph R := starGraph ⟨r, hr⟩
  have hT₀ : T₀.IsTree := isTree_starGraph _
  let : Nonempty {T : SimpleGraph R // T.IsTree} := ⟨⟨T₀, hT₀⟩⟩
  obtain ⟨T, hT⟩ := Finite.exists_min (fun T : {T : SimpleGraph R // T.IsTree} =>
    d.graphCost T.val)
  refine ⟨⟨T.val, d.isMinimumSpanningTree_iff_graphCost.mpr ⟨T.property,
    fun U hU => hT ⟨U, hU⟩⟩⟩, ?_⟩
  let := Fintype.ofFinite V
  -- Include the vertex set in the finite search space; the terminal star is feasible.
  let Feasible := {P : Σ S : Finset V, SimpleGraph S // R ⊆ P.1 ∧ P.2.IsTree}
  let : Nonempty Feasible := ⟨⟨⟨R, T₀⟩, Finset.Subset.rfl, hT₀⟩⟩
  obtain ⟨U, hU⟩ := Finite.exists_min (fun U : Feasible => d.graphCost U.val.2)
  exact ⟨U.val.1, U.val.2, U.property.1, U.property.2, fun S G hS hG => hU ⟨⟨S, G⟩, hS, hG⟩⟩

-- State the sum using the caller's edge enumeration rather than the classical one in `graphCost`.
private theorem graphCost_eq_sum {S : Finset V} (G : SimpleGraph S) [Fintype G.edgeSet] :
    d.graphCost G = ∑ e ∈ G.edgeFinset, d.edgeCost (e.map Subtype.val) := by
  unfold graphCost
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

private theorem graphCost_map_inclusion {A B : Finset V} (f : A ↪ B)
    (hf : ∀ x, (f x).val = x.val) (G : SimpleGraph A) :
    d.graphCost (G.map f) = d.graphCost G := by
  classical
  have hfin : (G.map f).edgeFinset = G.edgeFinset.map f.sym2Map := by
    ext e
    simp [Finset.mem_map]
  rw [d.graphCost_eq_sum (G.map f), d.graphCost_eq_sum G, hfin, Finset.sum_map]
  have he : (Subtype.val : B → V) ∘ f = Subtype.val := funext hf
  simp only [Function.Embedding.sym2Map_apply, Sym2.map_map, he]

private theorem graphCost_sup_edge {S : Finset V} (G : SimpleGraph S) {a b : S}
    (hab : a ≠ b) (hG : ¬G.Adj a b) :
    d.graphCost (G ⊔ edge a b) = d.weight a.val b.val + d.graphCost G := by
  classical
  have hfin : (G ⊔ edge a b).edgeFinset = insert s(a, b) G.edgeFinset := by
    ext e
    simp [edgeSet_edge_of_ne hab, or_comm]
  rw [d.graphCost_eq_sum (G ⊔ edge a b), d.graphCost_eq_sum G, hfin,
    Finset.sum_insert (fun h => hG (mem_edgeFinset.mp h))]
  rfl

-- Removing a leaf changes the cost by exactly the cost of its unique incident edge.
private theorem erase_leaf [DecidableEq V] {S : Finset V} (G : SimpleGraph S)
    (hG : G.IsTree) (v u : S) (hvu : G.Adj v u) (hu : ∀ w, G.Adj v w → w = u) :
    ∃ H : SimpleGraph (S.erase v.val), H.IsTree ∧
      d.graphCost G = d.weight v.val u.val + d.graphCost H := by
  classical
  let f : (S.erase v.val : Finset V) ↪ S :=
    ⟨fun x => ⟨x.val, Finset.mem_of_mem_erase x.property⟩, fun _ _ h =>
      Subtype.ext (congrArg (Subtype.val : S → V) h)⟩
  have hf (x : S.erase v.val) : f x ≠ v := fun h =>
    (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val h)
  let H := G.comap f
  let e : H ≃g G.induce ({v} : Set S)ᶜ :=
    { toEquiv :=
        { toFun := fun x => ⟨f x, hf x⟩
          invFun := fun x => ⟨x.val.val, Finset.mem_erase.mpr
            ⟨fun h => x.property (Subtype.ext h), x.val.property⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  have hv : G.degree v = 1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨u, hvu, hu⟩
  refine ⟨H, e.isTree_iff.mpr ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hv,
    hG.isAcyclic.induce _⟩, ?_⟩
  have hnot (b : S) : ¬ (H.map f).Adj v b := by
    rw [map_adj]
    rintro ⟨a, _, _, ha, _⟩
    exact hf a ha
  have hsplit : G = H.map f ⊔ edge v u := by
    ext a b
    simp only [sup_adj]
    constructor
    · intro hab
      by_cases ha : a = v
      · subst a
        exact Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, hu b hab⟩, G.ne_of_adj hab⟩)
      by_cases hb : b = v
      · subst b
        exact Or.inr ((edge_adj ..).mpr ⟨Or.inr ⟨hu a hab.symm, rfl⟩, G.ne_of_adj hab⟩)
      let a' : S.erase v.val := ⟨a.val, Finset.mem_erase.mpr ⟨mt Subtype.ext ha, a.property⟩⟩
      let b' : S.erase v.val := ⟨b.val, Finset.mem_erase.mpr ⟨mt Subtype.ext hb, b.property⟩⟩
      exact Or.inl ((map_adj ..).mpr ⟨a', b', hab, rfl, rfl⟩)
    · rintro (hab | hab)
      · obtain ⟨a', b', hab', rfl, rfl⟩ := (map_adj ..).mp hab
        exact hab'
      · rcases ((edge_adj ..).mp hab).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvu
        · exact hvu.symm
  calc
    d.graphCost G = d.graphCost (H.map f ⊔ edge v u) := congrArg d.graphCost hsplit
    _ = d.weight v.val u.val + d.graphCost (H.map f) :=
      d.graphCost_sup_edge _ (G.ne_of_adj hvu) (hnot _)
    _ = _ := by rw [d.graphCost_map_inclusion f (fun _ => rfl)]

-- Insert a trip from the leaf's neighbor to the leaf and back into the smaller tour.
private theorem exists_doubledTour (S : Finset V) (G : SimpleGraph S) (hG : G.IsTree) :
    ∃ L : List V, (∀ x ∈ S, x ∈ L) ∧ tourCost d.weight L = 2 * d.graphCost G := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    obtain hS | hS := subsingleton_or_nontrivial S
    · obtain ⟨x⟩ := hG.connected.nonempty
      have hbot : G = ⊥ := by
        ext a b
        simp [Subsingleton.elim a b]
      refine ⟨[x.val], fun y hy => List.mem_singleton.mpr
        (congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : S) x)), ?_⟩
      simp [tourCost, pathFrom, d.weight_self, hbot, graphCost]
    · obtain ⟨v, hv⟩ := hG.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, hvu, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      obtain ⟨H, hH, hcost⟩ := d.erase_leaf G hG v u hvu hu
      obtain ⟨L, hmem, hL⟩ := ih (S.erase v.val) (Finset.erase_ssubset v.property) H hH
      have huS : u.val ∈ S.erase v.val :=
        Finset.mem_erase.mpr ⟨mt Subtype.ext (G.ne_of_adj hvu.symm), u.property⟩
      obtain ⟨p, q, rfl⟩ := List.append_of_mem (hmem u.val huS)
      have hrot : (p ++ u.val :: q).rotate p.length = u.val :: (q ++ p) := by
        rw [List.rotate_append_length_eq]
        rfl
      rw [← tourCost_rotate d.weight _ p.length, hrot] at hL
      refine ⟨u.val :: v.val :: u.val :: (q ++ p), fun x hx => ?_, ?_⟩
      · by_cases h : x = v.val
        · simp [h]
        · have hm := hmem x (Finset.mem_erase.mpr ⟨h, hx⟩)
          simp only [List.mem_append, List.mem_cons] at hm ⊢
          tauto
      · simp only [tourCost, List.cons_append, pathFrom] at hL ⊢
        rw [hL, hcost, d.symmetric u.val v.val, two_mul, two_mul]
        ac_rfl

-- Use every consecutive edge of the list, ignoring loops and multiplicity.
private def listPath {S : Finset V} (a : S) : List S → SimpleGraph S
  | [] => ⊥
  | b :: L => edge a b ⊔ listPath b L

private theorem listPath_reachable {S : Finset V} (a : S) (L : List S) :
    ∀ x ∈ a :: L, (listPath a L).Reachable a x := by
  induction L generalizing a with
  | nil =>
    intro x hx
    rw [List.mem_singleton.mp hx]
  | cons b L ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · have hab : (listPath a (b :: L)).Reachable a b := by
        by_cases h : a = b
        · subst b
          rfl
        · apply Adj.reachable
          exact (le_sup_left (a := edge a b) (b := listPath b L))
            ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, h⟩)
      exact hab.trans ((ih b x hx).mono le_sup_right)

private theorem graphCost_listPath_le {S : Finset V} (a : S) (L : List S) :
    d.graphCost (listPath a L) ≤ pathFrom d.weight a.val (L.map Subtype.val) := by
  classical
  induction L generalizing a with
  | nil => rw [listPath, d.graphCost_eq_sum]; simp [pathFrom]
  | cons b L ih =>
    simp only [listPath, List.map_cons, pathFrom]
    by_cases h : edge a b ≤ listPath b L
    · rw [sup_eq_right.mpr h]
      exact (ih b).trans (le_add_of_nonneg_left zero_le)
    · rw [edge_le_iff, not_or] at h
      rw [sup_comm, d.graphCost_sup_edge _ h.1 h.2]
      exact add_le_add_right (ih b) _

private theorem exists_tree_le_tourCost (R : Finset V) (hR : R.Nonempty) {L : List V}
    (hL : ∀ x ∈ R, x ∈ L) (htri : ∀ x y z, d.weight x z ≤ d.weight x y + d.weight y z) :
    ∃ G : SimpleGraph R, G.IsTree ∧ d.graphCost G ≤ tourCost d.weight L := by
  classical
  let C := (L.filter (· ∈ R)).dedup
  have hsub : C.Sublist L := (List.dedup_sublist _).trans List.filter_sublist
  have hC (x : V) : x ∈ C ↔ x ∈ R := by
    simp only [C, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨hL x hx, hx⟩⟩
  let P : List R := C.attach.map fun x => ⟨x.val, (hC x.val).mp x.property⟩
  have hmap : P.map Subtype.val = C := by simp [P, List.map_map, Function.comp_def]
  have hP (x : R) : x ∈ P := by
    refine List.mem_map.mpr ⟨⟨x.val, (hC x.val).mpr x.property⟩, List.mem_attach _ _, ?_⟩
    exact Subtype.ext rfl
  obtain ⟨r, hr⟩ := hR
  have hne : P ≠ [] := List.ne_nil_of_mem (hP ⟨r, hr⟩)
  obtain ⟨a, Q, hQ⟩ := List.exists_cons_of_ne_nil hne
  have hConn : (listPath a Q).Connected := by
    have : Nonempty R := ⟨a⟩
    refine ⟨fun x y => ?_⟩
    exact (listPath_reachable a Q x (hQ ▸ hP x)).symm.trans
      (listPath_reachable a Q y (hQ ▸ hP y))
  obtain ⟨G, hG, hTree⟩ := hConn.exists_isTree_le
  refine ⟨G, hTree, ?_⟩
  calc
    d.graphCost G ≤ d.graphCost (listPath a Q) := by
      rw [d.graphCost_eq_sum G, d.graphCost_eq_sum (listPath a Q)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (edgeFinset_mono hG) (fun _ _ _ => zero_le)
    _ ≤ pathFrom d.weight a.val (Q.map Subtype.val) := d.graphCost_listPath_le a Q
    _ ≤ tourCost d.weight C := by
      rw [← hmap, hQ, List.map_cons, tourCost, pathFrom_append]
      exact le_add_of_nonneg_right zero_le
    _ ≤ tourCost d.weight L := tourCost_le_tourCost_of_sublist (fun _ _ => zero_le) htri hsub

-- Keep the `Fintype` binder from the original wanted statement.
set_option linter.unusedFintypeInType false in
/-- **The terminal MST is a 2-approximation for metric Steiner tree.** For a nonempty terminal
set in a finite complete graph with metric costs, a terminal MST and a minimum Steiner tree
exist. Every terminal MST costs at most twice any feasible Steiner tree, in particular twice an
optimal one.

Williamson and Shmoys, *The Design of Approximation Algorithms*, Exercise 2.5(a), printed p. 59. -/
theorem terminalMST_two_approx {V : Type*} [Fintype V]
    (d : Costs V) (R : Finset V) (hR : R.Nonempty)
    (htriangle : ∀ x y z, d.weight x z ≤ d.weight x y + d.weight y z) :
    (∃ T : SimpleGraph R, IsMinimumSpanningTree (d.completeEdgeWeight R) T) ∧
    (∃ (S : Finset V) (U : SimpleGraph S), d.IsMinimumSteinerTree R U) ∧
    ∀ (T : SimpleGraph R), IsMinimumSpanningTree (d.completeEdgeWeight R) T →
      ∀ (S : Finset V) (U : SimpleGraph S), R ⊆ S → U.IsTree →
        d.graphCost T ≤ 2 * d.graphCost U := by
  obtain ⟨hMST, hSteiner⟩ := d.exists_minimumTrees R hR
  refine ⟨hMST, hSteiner, fun T hT S U hRS hU => ?_⟩
  obtain ⟨L, hL, hcost⟩ := d.exists_doubledTour S U hU
  obtain ⟨G, hG, hle⟩ := d.exists_tree_le_tourCost R hR (fun x hx => hL x (hRS hx)) htriangle
  rw [← hcost]
  exact ((d.isMinimumSpanningTree_iff_graphCost.mp hT).2 G hG).trans hle

end Costs
end Cslib.Algorithms.Lean.Approximation.TerminalSteinerMST
