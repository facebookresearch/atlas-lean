/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.BoundaryGrouping

/-! # Reading a simple cyclic vertex word from any cut -/

namespace PlanarQueueNumber

open SimpleGraph List

/-- **Cyclic adjacency.** Consecutive letters are related, including the last-to-first pair. The
empty word is allowed. -/
@[expose] public def Rim {V : Type*} (R : V → V → Prop) (w : List V) : Prop :=
  w.IsChain R ∧ ∀ x ∈ w.getLast?, ∀ y ∈ w.head?, R x y

private theorem rim_append {V : Type*} {R : V → V → Prop} {u v : List V} (hu : u ≠ []) (hv : v ≠
    []) :
    Rim R (u++v) ↔ u.IsChain R ∧ v.IsChain R ∧ R (u.getLast hu) (v.head hv) ∧ R (v.getLast hv)
      (u.head hu) := by
  simp [Rim,List.isChain_append,List.head?_eq_some_head hu,List.head?_eq_some_head hv,
    List.getLast?_eq_some_getLast hu,List.getLast?_eq_some_getLast hv,List.head?_append,
      List.getLast?_append]
  tauto

-- Cutting between two consecutive segments and exchanging them does not change cyclic adjacency.
public theorem rim_swap {V : Type*} {R : V → V → Prop} {u v : List V} : Rim R (u++v) ↔ Rim R
    (v++u) := by
  by_cases hu : u = []
  · simp [hu]
  by_cases hv : v = []
  · simp [hv]
  rw [rim_append hu hv,rim_append hv hu]; tauto

-- Three nonempty blocks form a ring exactly when each block is a chain and the three joining
-- edges are present, including the wraparound edge.
public theorem rim_three {V : Type*} {R : V → V → Prop} {A : Fin 3 → List V} (hn : ∀ i, A i ≠ []) :
    Rim R (A 0 ++ A 1 ++ A 2) ↔ (∀ i, (A i).IsChain R) ∧
      ∀ i : Fin 3, R ((A i).getLast (hn i)) ((A (i+1)).head (hn _)) := by
  have h₀ := hn 0; have h₁ := hn 1; have h₂ := hn 2
  rw [rim_append (by simp [h₀]) h₂,List.isChain_append]
  simp only [List.getLast_append_of_ne_nil _ h₁,List.head_append_of_ne_nil h₀,
    List.getLast?_eq_some_getLast h₀,List.head?_eq_some_head h₁,Option.mem_some_iff,forall_eq']
  constructor
  · rintro ⟨⟨ha,hb,hab⟩,hc,hbc,hca⟩
    exact ⟨fun i => by fin_cases i <;> assumption,fun i => by fin_cases i <;> assumption⟩
  · rintro ⟨h,e⟩
    exact ⟨⟨h 0,h 1,e 0⟩,h 2,e 1,e 2⟩

-- Reversing a cyclic word preserves cyclic adjacency in an undirected graph.
public theorem rim_reverse {V : Type*} {H : SimpleGraph V} {w : List V} : Rim H.Adj w.reverse ↔ Rim
    H.Adj w := by
  have rel : (fun x y => H.Adj y x) = H.Adj := funext fun x => funext fun y => propext
    (H.adj_comm y x)
  simp only [Rim,List.isChain_reverse,rel,List.head?_reverse,List.getLast?_reverse]
  constructor <;> rintro ⟨hc,he⟩ <;> exact ⟨hc,fun _ hx _ hy => (he _ hy _ hx).symm⟩

/-- **Cyclic presentation of a graph.** A simple cyclic word represents $K$ when a test graph
contains its cyclic edges exactly when it contains $K$. This criterion is independent of
orientation and starting point. -/
@[expose] public def Represents {V : Type*} (K : SimpleGraph V) (w : List V) : Prop :=
  w.Nodup ∧ 3 ≤ w.length ∧ ∀ H : SimpleGraph V, Rim H.Adj w ↔ K ≤ H

private theorem chain_walk {V : Type*} {G H : SimpleGraph V} {a b : V} {p : G.Walk a b} :
    p.support.IsChain H.Adj ↔ p.toSubgraph.spanningCoe ≤ H := by
  have eqv (P : SimpleGraph V) {i j : V} (q : P.Walk i j) (a b : V) :
      q.toSubgraph.spanningCoe.Adj a b ↔ s(a,b) ∈ q.edges := Walk.adj_toSubgraph_iff_mem_edges
  induction p with
  | nil => exact ⟨fun _ x y h => ((show s(x,y) ∉ ([] : List (Sym2 V)) by simp)
    ((eqv _ _ _ _).mp h)).elim, fun _ => .singleton _⟩
  | @cons u v _ e q ih =>
    simp only [Walk.support_cons,List.isChain_cons,List.head?_eq_some_head q.support_ne_nil,
      Walk.head_support,Option.mem_some_iff,forall_eq',ih]
    constructor
    · rintro ⟨he,hq⟩ x y hxy
      rcases List.mem_cons.mp ((eqv _ _ _ _).mp hxy) with eq | h
      · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | exact he | exact he.symm
      · exact hq ((eqv _ _ _ _).mpr h)
    · intro hsub
      have has {x y : V} (hm : s(x,y) ∈ (Walk.cons e q).edges) : H.Adj x y := hsub
        ((eqv _ _ _ _).mpr hm)
      exact ⟨has List.mem_cons_self,fun x y h => has (List.mem_cons_of_mem _ ((eqv _ _ _ _).mp h))⟩

private theorem rim_snoc {V : Type*} {R : V → V → Prop} {w : List V} (h : w ≠ []) :
    Rim R w ↔ (w ++ [w.head h]).IsChain R := by
  simp [Rim,List.isChain_append,List.head?_eq_some_head h]

/-- **Cyclic presentation of a simple closed walk.** The support of a simple closed walk,
excluding its last repetition, represents its edge graph. -/
public theorem represents_walk {V : Type*} {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    (h : p.IsCycle) :
    Represents p.toSubgraph.spanningCoe p.support.dropLast := by
  have hl := h.three_le_length
  have hn : p.support.dropLast ≠ [] := by
    rw [ne_eq,List.dropLast_eq_nil_iff,p.length_support]
    omega
  refine ⟨p.support_dropLast h.not_nil ▸ h.isPath_dropLast.support_nodup,by simp; omega,fun H => ?_⟩
  have hd : p.support.dropLast.head hn = v := by
    rw [List.head_dropLast,Walk.head_support]
  rw [rim_snoc hn,hd,p.dropLast_support_concat,chain_walk]

-- Rotating two consecutive fragments preserves the represented graph.
public theorem represents_swap {V : Type*} {K : SimpleGraph V} {u v : List V} :
    Represents K (u++v) ↔ Represents K (v++u) := by
  simp only [Represents,List.length_append]
  have hn := (List.isRotated_append (l := u) (l' := v)).perm.nodup_iff
  constructor <;> rintro ⟨h,l,e⟩
  · exact ⟨hn.mp h,by omega,fun H => (rim_swap (u := v) (v := u)).trans (e H)⟩
  · exact ⟨hn.mpr h,by omega,fun H => (rim_swap (u := u) (v := v)).trans (e H)⟩

-- Reversing a simple cyclic presentation preserves the represented undirected graph.
public theorem represents_reverse {V : Type*} {K : SimpleGraph V} {w : List V} :
    Represents K w.reverse ↔ Represents K w := by
  simp only [Represents,List.nodup_reverse,List.length_reverse,rim_reverse]

end PlanarQueueNumber
