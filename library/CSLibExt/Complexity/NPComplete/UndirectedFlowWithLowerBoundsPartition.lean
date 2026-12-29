/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsNonIntegralDefs
public import CSLibExt.Computability.Complexity.Karp.Partition
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Fin.Tuple.Basic

/-!
# A flow network for binary PARTITION

The network has source 1, sink 2 and required net flow 1. The edge between 1 and 2 has
lower bound and capacity 1. Each list entry has its own two-edge path between 0 and 1,
with lower bound and capacity equal to the entry on both edges.

For a list of positive weights, the network admits a feasible real flow if and only if
some sublist has half the total weight.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsNonIntegral

open UndirectedFlowWithLowerBounds Partition BitstringEncoding
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted

/-- A list of $n$ natural numbers gives an undirected flow instance on vertices $0,\ldots,n+2$,
with source $1$, sink $2$ and required net flow $1$. The edge between $1$ and $2$ has lower
bound and capacity $1$. For each position $j$ (starting at $0$), the path from $0$ to $1$
through $j+3$ has both bounds on both edges equal to the entry at $j$. There are no other
edges. The empty list gives just the unit edge and an isolated vertex $0$. -/
public def partitionNetwork (w : List ℕ) : UndirectedFlowWithLowerBoundsInstance :=
  let spokes (a : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := (List.range w.length).map fun j =>
    (a, j + 3, w.getD j 0, w.getD j 0)
  (w.length + 3, (1, 2, 1, 1) :: (spokes 0 ++ spokes 1), 1, 2, 1)

/-- For a list of natural numbers $w_0,\ldots,w_{n-1}$, the partition network has $n+3$
vertices, source $1$, sink $2$ and required net flow $1$. Its edge records (endpoints, lower
bound, capacity) start with $(1,2,1,1)$. Next come $(0,j+3,w_j,w_j)$ in increasing order of
$j$ from $0$ to $n-1$, then $(1,j+3,w_j,w_j)$ in the same order. Both blocks are empty
when $n=0$. -/
public theorem partitionNetwork_eq (w : List ℕ) :
    partitionNetwork w =
      let spokes (a : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := (List.range w.length).map fun j =>
        (a, j + 3, w.getD j 0, w.getD j 0)
      (w.length + 3, (1, 2, 1, 1) :: (spokes 0 ++ spokes 1), 1, 2, 1) := by
  rw [partitionNetwork]

private theorem network_wellFormed {w : List ℕ} (hw : ∀ x ∈ w, 0 < x) :
    WellFormed (partitionNetwork w) := by
  have nodup (a : ℕ) : ((List.range w.length).map fun j => (a, j + 3)).Nodup :=
    List.nodup_range.map (by intro i j hij; simpa using hij)
  have pos (j : ℕ) (hj : j < w.length) : 0 < w.getD j 0 := by
    rw [List.getD_eq_getElem _ _ hj]
    exact hw _ (List.getElem_mem _)
  simp only [WellFormed, endpoints, partitionNetwork, List.map_cons, List.map_append,
    List.map_map, Function.comp_def, List.nodup_cons, List.nodup_append, nodup]
  refine ⟨⟨⟨?_, trivial, trivial, ?_⟩, ?_⟩, ?_, by omega, by omega, by decide⟩
  · simp
  · intro a ha b hb
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    simp
  · intro e he
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at he ⊢
    rcases he with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> simp <;> omega
  · intro e he
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨by decide, le_rfl⟩
    · exact ⟨pos i hi, le_rfl⟩
    · exact ⟨pos i hi, le_rfl⟩

-- Both symmetric bounds, extended by zero off the edges.
private def magnitude (w : List ℕ) : ℕ → ℕ → ℕ
  | 1, 2 | 2, 1 => 1
  | 0, j + 3 | 1, j + 3 | j + 3, 0 | j + 3, 1 => w.getD j 0
  | _, _ => 0

private theorem bounds (w : List ℕ) (u v : Fin (w.length + 3)) :
    capacity (partitionNetwork w) u v = magnitude w u v ∧
    lowerBound (partitionNetwork w) u v = magnitude w u v := by
  unfold capacity lowerBound
  cases h : edgeRecord (partitionNetwork w) u v with
  | some e =>
    have he := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp only [decide_eq_true_eq] at hp
    simp only [partitionNetwork, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with rfl | ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;>
      rcases hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [← h₁, ← h₂] <;> exact ⟨rfl, rfl⟩
  | none =>
    have absent := List.find?_eq_none.mp h
    simp only [partitionNetwork, List.forall_mem_cons, List.forall_mem_append,
      List.forall_mem_map, List.mem_range, decide_eq_true_eq] at absent
    obtain ⟨_ | _ | _ | i, hi⟩ := u
    all_goals obtain ⟨_ | _ | _ | j, hj⟩ := v <;>
      simp only [magnitude, Option.map_none, Option.getD_none, and_self]
    all_goals simp at absent
    all_goals grind

/-! ## Splitting the weights -/

-- An entry is sent in its entirety, either out or in.
private def Oriented (x a b : ℝ) : Prop := (a = x ∧ b = 0) ∨ (a = 0 ∧ b = x)

private theorem balance_iff (w : List ℕ) :
    (∃ a b : Fin w.length → ℝ, (∀ j, Oriented (w.get j) (a j) (b j)) ∧
      ∑ j, a j = ∑ j, b j) ↔ PartitionFeasible w := by
  have select (z : ℕ) : (∃ s : List ℕ, s.Sublist w ∧ s.sum = z) ↔
      ∃ S : Finset (Fin w.length), ∑ j ∈ S, w.get j = z := by
    simpa only [← List.ofFn_eq_map, List.ofFn_get, List.mem_finRange, implies_true, true_and]
      using List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange w.length) w.get z
  have total : ∑ j, (w.get j : ℝ) = w.sum := by exact_mod_cast Fin.sum_univ_getElem w
  constructor
  · rintro ⟨a, b, hab, h⟩
    let S := Finset.univ.filter fun j => b j = 0
    have ha : ((∑ j ∈ S, w.get j : ℕ) : ℝ) = ∑ j, a j := by
      rw [Nat.cast_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      rcases hab j with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
    have hs : (∑ j ∈ S, w.get j) * 2 = w.sum := by
      have hsum : ∑ j, (a j + b j) = (w.sum : ℝ) := by
        rw [← total]
        apply Finset.sum_congr rfl
        intro j _
        rcases hab j with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
      rw [Finset.sum_add_distrib, ← h, ← ha, ← mul_two] at hsum
      exact_mod_cast hsum
    obtain ⟨s, hsub, he⟩ := (select _).mpr ⟨S, rfl⟩
    exact ⟨s, hsub, by rw [he, hs]⟩
  · rintro ⟨s, hs, he⟩
    obtain ⟨S, hS⟩ := (select s.sum).mp ⟨s, hs, rfl⟩
    let a (j : Fin w.length) : ℝ := if j ∈ S then w.get j else 0
    refine ⟨a, fun j => w.get j - a j, fun j => ?_, ?_⟩
    · by_cases hj : j ∈ S <;> simp [Oriented, a, hj]
    · have h : (∑ j, a j) * 2 = (w.sum : ℝ) := by
        unfold a
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact_mod_cast hS.symm ▸ he
      rw [Finset.sum_sub_distrib, total, ← h, mul_two, add_sub_cancel_right]

-- The first three vertices are the balance vertex, source and sink respectively.
private def row {n : ℕ} {α : Type} (x y z : α) (t : Fin n → α) : Fin (n + 3) → α :=
  Fin.cons x (Fin.cons y (Fin.cons z t))

private noncomputable def route {n : ℕ} (a b : Fin n → ℝ) : Fin (n + 3) → Fin (n + 3) → ℝ :=
  row (row 0 0 0 a) (row 0 0 1 b) (fun _ => 0) (fun j => row (b j) (a j) 0 fun _ => 0)

private theorem route_edges {w : List ℕ} {a b : Fin w.length → ℝ}
    (hab : ∀ j, Oriented (w.get j) (a j) (b j)) :
    ∀ u v : Fin (w.length + 3),
      Oriented (magnitude w u v) (route a b u v) (route a b v u) := by
  have rev (j : Fin w.length) : Oriented (w.get j) (b j) (a j) := by
    rcases hab j with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact .inr ⟨hb, ha⟩
    · exact .inl ⟨hb, ha⟩
  have zero : Oriented 0 0 0 := .inl ⟨rfl, rfl⟩
  have one : Oriented 1 1 0 := .inl ⟨rfl, rfl⟩
  have one' : Oriented 1 0 1 := .inr ⟨rfl, rfl⟩
  simp only [Fin.forall_fin_succ, route, row, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, Fin.val_succ, magnitude, Nat.cast_zero, Nat.cast_one, List.getD_eq_get,
    zero, one, one', hab, rev, implies_true, and_self]

private theorem network_iff (w : List ℕ) :
    NonIntegralFeasible (partitionNetwork w) ↔ PartitionFeasible w := by
  rw [← balance_iff]
  simp only [NonIntegralFeasible, show (partitionNetwork w).1 = w.length + 3 from rfl,
    show (partitionNetwork w).2.2.1 = 1 from rfl,
    show (partitionNetwork w).2.2.2.1 = 2 from rfl, IsFeasibleFlow]
  constructor
  · rintro ⟨_, _, f, ⟨hn, hc, hf⟩, hd, -⟩
    change Fin (w.length + 3) → Fin (w.length + 3) → ℝ at f
    let z : Fin (w.length + 3) := 0
    let v (i : Fin w.length) := i.succ.succ.succ
    have cap (i k : Fin (w.length + 3)) : f i k ≤ (magnitude w i k : ℝ) :=
      (hc i k).trans_eq (congrArg Nat.cast (bounds w i k).1)
    refine ⟨fun j => f z (v j), fun j => f (v j) z, fun j => ?_, ?_⟩
    · have adj : (Graph (partitionNetwork w)).Adj z (v j) := by
        refine ⟨(Fin.succ_ne_zero _).symm, .inl ?_⟩
        simp [endpoints, partitionNetwork, z, v]
      obtain ⟨dir, lo⟩ := hd z (v j) adj
      rw [(bounds w z (v j)).2] at lo
      have h₁ := cap z (v j)
      have h₂ := cap (v j) z
      have em : magnitude w z (v j) = w.get j ∧ magnitude w (v j) z = w.get j :=
        ⟨List.getD_eq_get w 0 j, List.getD_eq_get w 0 j⟩
      rw [em.1] at lo h₁
      rw [em.2] at h₂
      rcases dir with h | h
      · exact .inr ⟨h, le_antisymm h₂ (lo.trans_eq (max_eq_right (h.trans_le (hn _ _))))⟩
      · exact .inl ⟨le_antisymm h₁ (lo.trans_eq (max_eq_left (h.trans_le (hn _ _)))), h⟩
    · have off (i k : Fin (w.length + 3)) (h : magnitude w i k = 0) : f i k = 0 :=
        le_antisymm (by simpa [h] using cap i k) (hn i k)
      have h := hf z (by simp [z, partitionNetwork]) (by simp [z, Fin.ext_iff, partitionNetwork])
      change (∑ i : Fin (w.length + 3), f i z) = ∑ i : Fin (w.length + 3), f z i at h
      simp only [Fin.sum_univ_succ] at h
      rw [off 0 z rfl, off (Fin.succ 0) z rfl, off (Fin.succ (Fin.succ 0)) z rfl,
        off z (Fin.succ 0) rfl, off z (Fin.succ (Fin.succ 0)) rfl] at h
      simpa [z, v] using h.symm
  · rintro ⟨a, b, hab, hsum⟩
    have pair := route_edges hab
    refine ⟨by simp, by simp, route a b, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro u v
      rcases pair u v with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    · intro u v
      rw [(bounds w u v).1]
      rcases pair u v with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    · change ∀ i : Fin (w.length + 3), i ≠ ⟨1, by omega⟩ → i ≠ ⟨2, by omega⟩ →
        ∑ k, route a b k i = ∑ k, route a b i k
      simp only [Fin.forall_fin_succ, Fin.sum_univ_succ, route, row, Fin.cons_zero,
        Fin.cons_succ, hsum]
      simpa [Fin.ext_iff] using (fun i => add_comm (a i) (b i))
    · intro u v _
      rw [(bounds w u v).2]
      rcases pair u v with ⟨h, k⟩ | ⟨h, k⟩ <;> simp [h, k]
    · let t : Fin (w.length + 3) := Fin.succ (Fin.succ 0)
      change ((1 : ℕ) : ℝ) ≤ (∑ i, route a b i t) - ∑ i, route a b t i
      simp only [t, Fin.sum_univ_succ, route, row, Fin.cons_zero, Fin.cons_succ]
      simp

/-- For a list of positive integers, the encoded partition network is a yes-instance of
undirected flow with lower bounds exactly when a sublist has half the total weight. Flow
values may be real, but each edge carries flow in at most one direction. This includes the
empty list, whose empty sublist has weight zero. -/
public theorem nonIntegralDec_partitionNetwork {w : List ℕ} (hw : ∀ x ∈ w, 0 < x) :
    nonIntegralDec (bitEncode (partitionNetwork w)) = true ↔ PartitionFeasible w := by
  simp [nonIntegralDec, network_wellFormed hw, network_iff]

end MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsNonIntegral
