/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Parents

/-!
# Edges and clusters of a numbered job list
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads

open Finset

variable {n m : ℕ} {J : List Job} {v : Token n m → ℕ} {w : Fin n → ℕ} {P C K : ℕ}

/-- A numbering of the jobs of `J` by tokens, with the masses, depths and parents of its rows. -/
structure Catalog (J : List Job) (P C : ℕ) (w : Fin n → ℕ) (v : Token n m → ℕ) where
  /-- The bijection between the tokens and the positions of the job list. -/
  idx : Token n m ≃ Fin J.length
  /-- The index of a token is its position. -/
  idx_val : ∀ x, (idx x).val = pos x
  /-- The row of a token lists its mass, its depth and the address of its parent. -/
  row : ∀ x, J.get (idx x) = (v x, ratio x, addr (parent x))
  /-- The edge length computed from a row equals the parent cost. -/
  leg_cost : ∀ x, C * (if ratio x = 0 then v x else P * ratio x * v x) = parentCost P C w v x
  /-- The depth scale is positive. -/
  hp : 0 < P
  /-- The overall scale is positive. -/
  hc : 0 < C
  /-- Every mass is positive. -/
  hv : ∀ x, 0 < v x

private theorem addr_lt (x : Token n m) : addr (parent x) < pos x + 1 := by
  rcases x with ⟨i,k⟩ | y
  · by_cases h : k.val = 0
    · simp [addr, parent, point, owner, Fin.ext_iff, h]
    · simp [addr, parent, point, owner, Fin.ext_iff, Ne.symm h, pos]
      omega
  · simp [addr, parent, owner]

private theorem zipped {α : Type} (l : List α) (a : α) (i : ℕ) :
    (a,i) ∈ l.zipIdx ↔ ∃ k : Fin l.length, l.get k = a ∧ k.val = i := by
  constructor
  · intro h
    obtain ⟨-,hi,ha⟩ := List.mem_zipIdx h
    refine ⟨⟨i, by omega⟩, ?_, rfl⟩
    simpa using ha.symm
  · rintro ⟨k,rfl,rfl⟩
    exact List.mem_iff_getElem.mpr ⟨k.val,by simp,by simp [List.getElem_zipIdx]⟩

private theorem clone_valid (i : Fin (cloneParents J).length) :
    ∃ j : Fin J.length, (cloneParents J).get i = j.val + 1 := by
  have hi := List.get_mem (cloneParents J) i
  change _ ∈ J.zipIdx.flatMap (fun p => List.replicate (p.1.1 - 1) (p.2 + 1)) at hi
  rw [List.mem_flatMap] at hi
  obtain ⟨⟨a,k⟩,hk,h⟩ := hi
  obtain ⟨j, -, rfl⟩ := (zipped J a k).mp hk
  exact ⟨j, (List.mem_replicate.mp h).2⟩

private theorem clone_count (j : Fin J.length) :
    (∑ i, if (cloneParents J).get i = j.val + 1 then 1 else 0) = (J.get j).1 - 1 := by
  simp only [List.get_eq_getElem]
  rw [Fin.sum_univ_fun_getElem _ (fun k => if k = j.val + 1 then 1 else 0), cloneParents,
    List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
    ← Fin.sum_univ_fun_getElem]
  have h : J.zipIdx.length = J.length := List.length_zipIdx
  rw [sum_eq_single_of_mem (Fin.cast h.symm j) (mem_univ _)]
  · simp [List.getElem_zipIdx, List.sum_replicate]
  · intro i _ hi
    have hn : i.val ≠ j.val := fun e => hi (Fin.ext e)
    simp [List.getElem_zipIdx, List.sum_replicate, hn]

private def spring (P C : ℕ) (p : Job × ℕ) : Job :=
  (p.1.2.2, p.2 + 1, C * (if p.1.2.1 = 0 then p.1.1 else P * p.1.2.1 * p.1.1))

private def twig (N : ℕ) (p : ℕ × ℕ) : Job := (p.1, N + p.2 + 1, 1)

private theorem edges_tree (J : List Job) (P C K : ℕ) :
    (tree J P C K).2.1 = J.zipIdx.map (spring P C) ++ (cloneParents J).zipIdx.map (twig J.length) :=
  rfl

private theorem columns {α : Type} (l : List α) (N : ℕ) :
    l.zipIdx.map (fun p => N + p.2 + 1) = List.range' (1 + N) l.length := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [List.getElem_zipIdx,List.getElem_range']
  omega

namespace Catalog

variable (A : Catalog J P C w v)

include A in
private theorem edge_cases {e : Job} (h : e ∈ (tree J P C K).2.1) :
    (∃ x : Token n m, e = (addr (parent x), pos x + 1, parentCost P C w v x)) ∨
    ∃ i : Fin (cloneParents J).length, e = ((cloneParents J).get i, J.length + i.val + 1, 1) := by
  rw [edges_tree, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨⟨a,i⟩,hi,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,rfl,rfl⟩ := (zipped _ _ _).mp hi
    obtain ⟨x,rfl⟩ := A.idx.surjective j
    left
    refine ⟨x,?_⟩
    simp only [spring, A.row, A.idx_val, A.leg_cost]
  · obtain ⟨⟨a,i⟩,hi,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,rfl,rfl⟩ := (zipped _ _ _).mp hi
    exact .inr ⟨j,rfl⟩

include A in
/-- The edges of the constructed tree form a parent list. -/
theorem data (K : ℕ) : Parents (tree J P C K) where
  ordered e he := by
    rcases A.edge_cases he with ⟨x,rfl⟩ | ⟨i,rfl⟩
    · refine ⟨addr_lt x,?_⟩
      change 0 < parentCost P C w v x
      rw [← A.leg_cost]
      apply Nat.mul_pos A.hc
      split
      · exact A.hv _
      · next h => exact Nat.mul_pos (Nat.mul_pos A.hp (Nat.pos_of_ne_zero h)) (A.hv _)
    · obtain ⟨j,hj⟩ := clone_valid i
      simp only [hj]
      omega
  targets := by
    rw [edges_tree, List.map_append, List.map_map, List.map_map, List.length_append,
      List.length_map, List.length_map, List.length_zipIdx, List.length_zipIdx,
      ← List.range'_append_1]
    exact congrArg₂ (· ++ ·) (by simpa [Function.comp_def, spring] using columns J 0)
      (columns (cloneParents J) J.length)
  length := by rw [edges_tree]; simp [tree]
  root := rfl

private noncomputable def readAddr (a : ℕ) : Option (Token n m) :=
  if h : 0 < a ∧ a ≤ J.length then some (A.idx.symm ⟨a - 1, by omega⟩) else none

private noncomputable def label (a : Fin (tree J P C K).1) : Option (Token n m) :=
  if h : J.length < a.val then
    A.readAddr ((cloneParents J).get ⟨a.val - J.length - 1, by
      have ha := a.isLt
      change a.val < J.length + (cloneParents J).length + 1 at ha
      omega⟩)
  else A.readAddr a.val

private noncomputable def node (K : ℕ) (x : Option (Token n m)) : Fin (tree J P C K).1 :=
  ⟨addr x, by
    change addr x < J.length + (cloneParents J).length + 1
    cases x with
    | none => simp [addr]
    | some x =>
      have h := (A.idx x).isLt
      rw [A.idx_val] at h
      simp [addr]; omega⟩

@[simp] private theorem read_zero : A.readAddr 0 = none := by simp [readAddr]

@[simp] private theorem read_idx (x : Token n m) : A.readAddr (pos x + 1) = some x := by
  have h := (A.idx x).isLt
  rw [A.idx_val] at h
  unfold readAddr
  rw [dite_eq_left (by omega)]
  congr 1
  exact (A.idx.symm_apply_eq).mpr (Fin.ext (by simp [A.idx_val]))

private theorem label_node (K : ℕ) (x : Option (Token n m)) : A.label (A.node K x) = x := by
  cases x with
  | none => simp [node, label, addr]
  | some x =>
    have h := (A.idx x).isLt
    rw [A.idx_val] at h
    simp [node, label, addr, Nat.not_lt.mpr h]

private def leaf (J : List Job) (P C K : ℕ) (i : Fin (cloneParents J).length) :
    Fin (tree J P C K).1 :=
  ⟨J.length + i.val + 1, Nat.succ_lt_succ (Nat.add_lt_add_left i.isLt _)⟩

private theorem label_leaf (K : ℕ) (i : Fin (cloneParents J).length) :
    A.label (leaf J P C K i) = A.readAddr ((cloneParents J).get i) := by
  unfold label leaf
  simp only [dite_eq_left (by omega : J.length < J.length + i.val + 1)]
  congr 2
  exact Fin.ext (by simp; omega)

include A in
private theorem vertices (a : Fin (tree J P C K).1) :
    (∃ x, a = A.node K x) ∨ ∃ i, a = leaf J P C K i := by
  have h := a.isLt
  change a.val < J.length + (cloneParents J).length + 1 at h
  by_cases ha : J.length < a.val
  · exact .inr ⟨⟨a.val - J.length - 1, by omega⟩, Fin.ext (by simp [leaf]; omega)⟩
  left
  by_cases hz : a.val = 0
  · exact ⟨none, Fin.ext hz⟩
  obtain ⟨x,hx⟩ := A.idx.surjective ⟨a.val - 1,by omega⟩
  have hh : pos x = a.val - 1 := (A.idx_val x).symm.trans (congrArg Fin.val hx)
  exact ⟨some x, Fin.ext (by simp [node, addr]; omega)⟩

include A in
private theorem leaf_index (i : Fin (cloneParents J).length) :
    ∃ x : Token n m, (cloneParents J).get i = pos x + 1 := by
  obtain ⟨j,h⟩ := clone_valid i
  obtain ⟨x,rfl⟩ := A.idx.surjective j
  exact ⟨x,h.trans (congrArg (· + 1) (A.idx_val _))⟩

private theorem label_extra (K : ℕ) (i : Fin (cloneParents J).length) (x : Token n m) :
    A.label (leaf J P C K i) = some x ↔ (cloneParents J).get i = pos x + 1 := by
  obtain ⟨y,h⟩ := A.leaf_index i
  rw [A.label_leaf, h, A.read_idx, Option.some.injEq, Nat.succ_inj, pos_inj.eq_iff]

open Classical in
private theorem size (K : ℕ) (x : Token n m) :
    #(univ.filter (fun a : Fin (tree J P C K).1 => A.label a = some x)) = v x := by
  rw [card_filter]
  suffices hs : (∑ a : Fin (J.length + (cloneParents J).length + 1),
      if A.label (K := K) a = some x then 1 else 0) = v x by
    refine Eq.trans (sum_congr rfl ?_) hs
    intro i _
    split_ifs <;> rfl
  rw [Fin.sum_univ_succ, Fin.sum_univ_add]
  have hroot : A.label (K := K) ⟨0,by change 0 < J.length + (cloneParents J).length + 1; omega⟩ =
      none := A.label_node K none
  have hmain : (∑ j : Fin J.length,
      if A.label (K := K) (Fin.castAdd (cloneParents J).length j).succ = some x
        then 1 else 0) = 1 := by
    have eq (j : Fin J.length) : A.label (K := K) (Fin.castAdd (cloneParents J).length j).succ =
        some x ↔ j = A.idx x := by
      obtain ⟨y,rfl⟩ := A.idx.surjective j
      have he : (Fin.castAdd (cloneParents J).length (A.idx y)).succ = A.node K (some y) :=
        Fin.ext (congrArg (· + 1) (A.idx_val y))
      rw [he, A.label_node, Option.some.injEq, A.idx.injective.eq_iff]
    simp_rw [eq]
    simp
  have hex : (∑ i : Fin (cloneParents J).length,
      if A.label (K := K) (Fin.natAdd J.length i).succ = some x then 1 else 0) = v x - 1 := by
    change (∑ i, if A.label (leaf J P C K i) = some x then 1 else 0) = _
    simp_rw [A.label_extra]
    have hh := clone_count (A.idx x)
    rw [A.idx_val, A.row] at hh
    exact hh
  rw [hmain,hex]
  split
  · next h => have bad := hroot.symm.trans h; contradiction
  · have := A.hv x
    omega

include A in
private theorem edge_main (K : ℕ) (x : Token n m) :
    (addr (parent x), pos x + 1, parentCost P C w v x) ∈ (tree J P C K).2.1 := by
  rw [edges_tree, List.mem_append]
  refine .inl (List.mem_map.mpr ⟨(J.get (A.idx x),pos x),
    (zipped _ _ _).mpr ⟨A.idx x,rfl,A.idx_val x⟩,?_⟩)
  simp only [spring,A.row,A.leg_cost]

private theorem edge_leaf (J : List Job) (P C K : ℕ) (i : Fin (cloneParents J).length) :
    ((cloneParents J).get i, J.length + i.val + 1, 1) ∈ (tree J P C K).2.1 := by
  rw [edges_tree, List.mem_append]
  exact .inr (List.mem_map.mpr ⟨((cloneParents J).get i,i.val),
    (zipped _ _ _).mpr ⟨i,rfl,rfl⟩,rfl⟩)

private theorem metric_bound {u z : Fin (tree J P C K).1} (e : Job) (he : e ∈ (tree J P C K).2.1)
    (hu : u.val = e.1) (hz : z.val = e.2.1) :
    dist P C w v (A.label u) (A.label z) ≤ edgeLength (tree J P C K) s(u,z) := by
  rw [(edge_spec (A.data K) he hu hz).2]
  rcases A.edge_cases he with ⟨x,rfl⟩ | ⟨i,rfl⟩
  · have eu : u = A.node K (parent x) := Fin.ext hu
    have ez : z = A.node K (some x) := Fin.ext hz
    rw [eu, ez, A.label_node, A.label_node, dist_parent]
  · obtain ⟨x,hx⟩ := A.leaf_index i
    have eu : u = A.node K (some x) := Fin.ext (hu.trans hx)
    have ez : z = leaf J P C K i := Fin.ext hz
    rw [eu, ez, A.label_node, (A.label_extra K i x).mpr hx, dist_self]
    exact Nat.zero_le _

/-- The labelling of the vertices of the constructed tree by the jobs. -/
@[no_expose]
noncomputable def frame (K : ℕ) : Frame (tree J P C K) P C w v where
  label := A.label
  atNode := A.node K
  idNode := A.label_node K
  root_val := rfl
  root_unique a ha := by
    rcases A.vertices a with ⟨x,rfl⟩ | ⟨i,rfl⟩
    · rw [A.label_node] at ha; rw [ha]
    · obtain ⟨x,hx⟩ := A.leaf_index i
      rw [(A.label_extra K i x).mpr hx] at ha
      contradiction
  count := A.size K
  short x a ha := by
    rcases A.vertices a with ⟨y,rfl⟩ | ⟨i,rfl⟩
    · rw [A.label_node] at ha; exact .inl (congrArg (A.node K) ha)
    · exact .inr (edge_spec (A.data K) (edge_leaf J P C K i) ((A.label_extra K i x).mp ha).symm rfl)
  branch x := edge_spec (A.data K) (A.edge_main K x) rfl rfl
  lipschitz a z h := by
    obtain ⟨e,he,⟨ha,hz⟩ | ⟨hz,ha⟩⟩ := edge_witness h
    · exact A.metric_bound e he ha hz
    · rw [dist_flip, Sym2.eq_swap]
      exact A.metric_bound e he hz ha

end Catalog

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads
