/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTreeDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite networks of lattice points

An indexed family may contain loops and repeated undirected links. Its cost counts every
index, so it bounds the cost of a tree as soon as the links connect the vertex set.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree

open Finset SimpleGraph

local notation "Pt" => (ℤ × ℤ)

/-- For a graph on a finite set of lattice points, `finsum_mem_eq_toFinset_sum`
expresses the total rectilinear weight as a sum over its edge finset. -/
public theorem totalWeight_eq_sum {V : Finset Pt} (G : SimpleGraph V) [Fintype G.edgeSet] :
    totalWeight G = ∑ e ∈ G.edgeFinset, edgeWeight e :=
  finsum_mem_eq_toFinset_sum edgeWeight G.edgeSet

public theorem edgeWeight_nonneg {V : Finset Pt} (e : Sym2 V) : 0 ≤ edgeWeight e := by
  induction e using Sym2.inductionOn with
  | _ a b => exact add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- On a connected graph, `SimpleGraph.Reachable.mem_subgraphVerts` propagates a
predicate preserved along edges from any vertex where it holds to every vertex. -/
public theorem propagate {V : Type} {G : SimpleGraph V} (h : G.Connected)
    (p : V → Prop) (hp : ∀ x y, G.Adj x y → p x → p y) (x y : V) (hx : p x) : p y :=
  (h x y).mem_subgraphVerts (H := (⊤ : G.Subgraph).induce {v | p v})
    (fun a ha b hab ↦ ⟨ha, hp a b hab ha, hab⟩) hx

/-- For finitely many indexed links on a nonempty finite set of integer points, if every
predicate constant across each link is constant on the set, there is a spanning tree of
rectilinear cost at most the sum of link costs. Loops and repetitions are permitted. -/
public theorem tree_of_links {V : Finset Pt} [Nonempty V] {I : Type} (s : Finset I) (a b : I → V)
    (h : ∀ p : V → Prop, (∀ i ∈ s, p (a i) ↔ p (b i)) → ∀ x y, p x → p y) :
    ∃ T : SimpleGraph V, T.IsTree ∧ totalWeight T ≤ ∑ i ∈ s, rectilinear (a i) (b i) := by
  classical
  let links := s.image fun i ↦ s(a i, b i)
  let G : SimpleGraph V := fromEdgeSet ↑links
  have conn : G.Connected := by
    constructor
    intro x y
    refine h (G.Reachable x) ?_ x y (Reachable.refl _)
    intro i hi
    by_cases eq : a i = b i
    · rw [eq]
    have e : G.Adj (a i) (b i) :=
      (fromEdgeSet_adj _).mpr ⟨mem_image.mpr ⟨i, hi, rfl⟩, eq⟩
    exact ⟨fun p ↦ p.trans e.reachable, fun p ↦ p.trans e.symm.reachable⟩
  obtain ⟨T, le, ht⟩ := conn.exists_isTree_le
  have sub : T.edgeFinset ⊆ links := by
    intro e he
    have he' : e ∈ G.edgeSet := mem_edgeFinset.mp (edgeFinset_mono le he)
    simp only [G, edgeSet_fromEdgeSet] at he'
    exact he'.1
  refine ⟨T, ht, ?_⟩
  rw [totalWeight_eq_sum]
  exact (sum_le_sum_of_subset_of_nonneg sub fun e _ _ ↦ edgeWeight_nonneg e).trans
    (sum_image_le_of_nonneg fun e _ ↦ edgeWeight_nonneg e)

/-- A finite list of directed links witnesses feasibility if every terminal is the root
or a child, every parent is the root or a child of strictly lower rank, and total
rectilinear cost is within budget. The rank can repeat on unrelated links. -/
public theorem feasible_of_ranked {α : Type} (l : List α) (r : Pt) (a b : α → Pt) (n : α → ℕ)
    {i : RectilinearSteinerTreeInstance}
    (cover : ∀ v ∈ points i, v = r ∨ ∃ t ∈ l, a t = v)
    (parent : ∀ t ∈ l, b t = r ∨ ∃ u ∈ l, a u = b t ∧ n u < n t)
    (cost : (l.map fun t ↦ rectilinear (a t) (b t)).sum ≤ (i.2 : ℤ)) :
    RectilinearSteinerTreeFeasible i := by
  classical
  let Q := insert r (l.map a).toFinset
  let V := points i ∪ Q
  let root : V := ⟨r, mem_union_right _ (mem_insert_self _ _)⟩
  have ma (t : α) (ht : t ∈ l) : a t ∈ V :=
    mem_union_right _ (mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)))
  have mb (t : α) (ht : t ∈ l) : b t ∈ V := by
    rcases parent t ht with hr | ⟨u, hu, he, -⟩
    · rw [hr]
      exact root.property
    · rw [← he]
      exact ma u hu
  let A (j : Fin l.length) : V := ⟨a (l.get j), ma _ (l.get_mem j)⟩
  let B (j : Fin l.length) : V := ⟨b (l.get j), mb _ (l.get_mem j)⟩
  have : Nonempty V := ⟨root⟩
  have bound : (∑ j, rectilinear (A j) (B j)) ≤ (i.2 : ℤ) := by
    rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn] at cost
    exact cost
  suffices h : ∀ p : V → Prop, (∀ j ∈ univ, p (A j) ↔ p (B j)) → ∀ x y, p x → p y by
    obtain ⟨T, ht, hw⟩ := tree_of_links univ A B h
    exact ⟨Q, T, ht, hw.trans bound⟩
  intro p step
  have toRoot (j : Fin l.length) : p (A j) ↔ p root := by
    induction j using WellFounded.induction (measure (fun k ↦ n (l.get k))).wf with
    | h j ih =>
      rw [step j (mem_univ _)]
      rcases parent _ (l.get_mem j) with hr | ⟨u, hu, he, hn⟩
      · rw [show B j = root from Subtype.ext hr]
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hu
      rw [show B j = A k from Subtype.ext he.symm]
      exact ih k hn
  have all (x : V) : p x ↔ p root := by
    have hx : x.val = r ∨ ∃ t ∈ l, a t = x.val := by
      rcases mem_union.mp x.property with h | h
      · exact cover _ h
      simpa [Q] using h
    rcases hx with h | ⟨t, ht, he⟩
    · rw [show x = root from Subtype.ext h]
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ht
    rw [show x = A j from Subtype.ext he.symm]
    exact toRoot j
  exact fun x y hx ↦ (all y).mpr ((all x).mp hx)

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree
