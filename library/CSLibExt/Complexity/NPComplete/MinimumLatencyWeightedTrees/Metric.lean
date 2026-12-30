/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Walk
import Mathlib.Tactic.Ring

/-!
# The metric of the tree with clusters contracted
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads

open Finset SimpleGraph

variable {n m : ℕ} {v : Token n m → ℕ} {w : Fin n → ℕ} {P C : ℕ} {I : Instance}

open Classical in
private noncomputable def fork {α β : Type} (f : α → β) (h : α → ℕ) (x y : α) :=
  if f x = f y then 0 else h x + h y

private theorem fork_triangle {α β : Type} (f : α → β) (h : α → ℕ)
    (H : ∀ x y, f x = f y → h x = h y) (x y z : α) :
    fork f h x z ≤ fork f h x y + fork f h y z := by
  have h₁ := H x y
  have h₂ := H y z
  unfold fork
  split_ifs <;> first | omega | solve | exact (by grind)

/-- The scaled tree distance between two jobs, where `none` stands for the root. -/
@[no_expose]
noncomputable def dist (P C : ℕ) (w : Fin n → ℕ) (v : Token n m → ℕ)
    (x y : Option (Token n m)) :=
  C * (P * fork id (fun a => a.elim 0 (leg v)) x y +
    fork (Option.map owner) (fun a => a.elim 0 (anchor w)) x y)

private theorem dist_triangle (P C : ℕ) (w : Fin n → ℕ) (v : Token n m → ℕ) (x y z) :
    dist P C w v x z ≤ dist P C w v x y + dist P C w v y z := by
  unfold dist
  rw [← mul_add, add_add_add_comm, ← mul_add]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (fork_triangle _ _ (fun a b h => congrArg _ h) _ _ _)
  · apply fork_triangle
    rintro (_ | a) (_ | b) h <;>
      simp only [Option.map_none, Option.elim_none, Option.map_some, Option.some.injEq,
        Option.elim_some, reduceCtorEq] at h ⊢
    exact anchor_eq w h

/-- The distance is symmetric. -/
theorem dist_flip (P C : ℕ) (w : Fin n → ℕ) (v : Token n m → ℕ) (x y) :
    dist P C w v x y = dist P C w v y x := by
  unfold dist fork
  simp only [@eq_comm _ (id x), @eq_comm _ (Option.map owner x)]
  split_ifs <;> ring

/-- The distance from a point to itself is zero. -/
@[simp] theorem dist_self (P C : ℕ) (w : Fin n → ℕ) (v : Token n m → ℕ) (x) :
    dist P C w v x x = 0 := by simp [dist, fork]

@[simp] private theorem dist_start (P C : ℕ) (w : Fin n → ℕ) (v : Token n m → ℕ) (x) :
    dist P C w v none (some x) = fromRoot P C w v x := by simp [dist, fork, fromRoot]

private theorem dist_two (P C : ℕ) (w : Fin n → ℕ) (v : Token n m → ℕ) (x y) (h : x ≠ y) :
    dist P C w v (some x) (some y) = between P C w v x y := by
  simp [dist, fork, h, between]

open Classical in
/-- The parent of a job: the first job of its arm, or the root, written `none`. -/
def parent (x : Token n m) : Option (Token n m) :=
  if owner x = x then none else some (owner x)

open Classical in
/-- The length of the edge from a job to its parent. -/
def parentCost (P C : ℕ) (w : Fin n → ℕ) (v : Token n m → ℕ) (x : Token n m) :=
  if owner x = x then fromRoot P C w v x else C * (P * leg v x)

private theorem owner_fixed (x : Token n m) : owner (owner x) = owner x := by
  cases x <;> rfl

private theorem stem_zero (x : Token n m) (hne : owner x ≠ x) (v : Token n m → ℕ) :
    leg v (owner x) = 0 := by
  rcases x with ⟨i,k⟩ | y
  · simp [owner, point, leg, ratio]
  · exact (hne rfl).elim

/-- The distance from a job to its parent is the length of the edge between them. -/
theorem dist_parent (P C : ℕ) (w : Fin n → ℕ) (v : Token n m → ℕ) (x) :
    dist P C w v (parent x) (some x) = parentCost P C w v x := by
  unfold parent parentCost
  split
  · exact dist_start _ _ _ _ _
  · next h => rw [dist_two _ _ _ _ _ _ h]; simp [between, owner_fixed, stem_zero x h]

open Classical in
/-- A labelling of the vertices of `I` by jobs whose edges match the job distances. -/
structure Frame (I : Instance) (P C : ℕ) (w : Fin n → ℕ) (v : Token n m → ℕ) where
  /-- The job to which a vertex belongs, or `none` for the root. -/
  label : Fin I.1 → Option (Token n m)
  /-- The main vertex of a job, or the root for `none`. -/
  atNode : Option (Token n m) → Fin I.1
  /-- The main vertex of a job carries the label of that job. -/
  idNode : ∀ x, label (atNode x) = x
  /-- The vertex for `none` is the root named by the instance. -/
  root_val : (atNode none).val = I.2.2.1
  /-- Only the root has the label `none`. -/
  root_unique : ∀ a, label a = none → a = atNode none
  /-- Each job labels as many vertices as it has mass. -/
  count : ∀ x, #(univ.filter (fun a => label a = some x)) = v x
  /-- A vertex labelled by a job is its main vertex or a neighbour of it at distance one. -/
  short : ∀ x a, label a = some x → a = atNode (some x) ∨
    (Graph I).Adj (atNode (some x)) a ∧ edgeLength I s(atNode (some x),a) = 1
  /-- The main vertex of a job is joined to that of its parent by an edge of the parent cost. -/
  branch : ∀ x, (Graph I).Adj (atNode (parent x)) (atNode (some x)) ∧
    edgeLength I s(atNode (parent x),atNode (some x)) = parentCost P C w v x
  /-- The distance between the labels of adjacent vertices is at most the edge length. -/
  lipschitz : ∀ a b, (Graph I).Adj a b → dist P C w v (label a) (label b) ≤ edgeLength I s(a,b)

variable (A : Frame I P C w v)

private theorem walk_ge {a b : Fin I.1} (p : (Graph I).Walk a b) :
    dist P C w v (A.label a) (A.label b) ≤ walkLength I p := by
  induction p with
  | nil => simp
  | @cons a u b h p ih =>
    refine (dist_triangle _ _ _ _ _ (A.label u) _).trans ?_
    simpa only [walkLength, Walk.edges_cons, List.map_cons, List.sum_cons] using
      Nat.add_le_add (A.lipschitz a u h) ih

private theorem reach_hub (x : Token n m) :
    ∃ p : (Graph I).Walk (A.atNode (some (owner x))) (A.atNode (some x)),
      walkLength I p ≤ C * (P * leg v x) := by
  by_cases h : owner x = x
  · rw [h]; exact ⟨.nil, by simp [walkLength]⟩
  have e := A.branch x
  rw [parent, ite_eq_right h, parentCost, ite_eq_right h] at e
  exact ⟨.cons e.1 .nil, by simp [walkLength, e.2]⟩

private theorem reach_node (x : Token n m) :
    ∃ p : (Graph I).Walk (A.atNode none) (A.atNode (some x)),
      walkLength I p ≤ fromRoot P C w v x := by
  by_cases h : owner x = x
  · have e := A.branch x
    rw [parent, ite_eq_left h, parentCost, ite_eq_left h] at e
    exact ⟨.cons e.1 .nil, by simp [walkLength, e.2]⟩
  obtain ⟨q,hq⟩ := reach_hub A x
  have e := A.branch (owner x)
  rw [parent, ite_eq_left (owner_fixed x), parentCost, ite_eq_left (owner_fixed x),
    fromRoot, stem_zero _ h, anchor_eq w (owner_fixed x)] at e
  refine ⟨(Walk.cons e.1 .nil).append q, ?_⟩
  rw [join_len, fromRoot, Nat.mul_add C (P * leg v x) (anchor w x),
    Nat.add_comm (C * (P * leg v x))]
  apply Nat.add_le_add _ hq
  simp [walkLength, e.2]

private theorem reach_between (x y : Token n m) :
    ∃ p : (Graph I).Walk (A.atNode (some x)) (A.atNode (some y)),
      walkLength I p ≤ between P C w v x y := by
  unfold between
  split
  · next h =>
    have ha' := reach_hub A x
    rw [h] at ha'
    obtain ⟨a,ha⟩ := ha'
    obtain ⟨b,hb⟩ := reach_hub A y
    refine ⟨a.reverse.append b, ?_⟩
    rw [join_len, rev_len, add_zero, mul_add P, mul_add C]
    exact Nat.add_le_add ha hb
  · obtain ⟨a,ha⟩ := reach_node A x
    obtain ⟨b,hb⟩ := reach_node A y
    refine ⟨a.reverse.append b, ?_⟩
    rw [join_len, rev_len]
    refine (Nat.add_le_add ha hb).trans_eq ?_
    unfold fromRoot
    ring

open Classical in
/-- The layout determined by a frame. -/
@[no_expose]
noncomputable def Frame.layout (A : Frame I P C w v) : Layout I P C w v := by
  exact {
  root := A.atNode none
  root_val := A.root_val
  center x := A.atNode (some x)
  block x := univ.filter fun a => A.label a = some x
  center_mem x := mem_filter.mpr ⟨mem_univ _, A.idNode _⟩
  size := A.count
  census F := by
    rw [← sum_fiberwise univ A.label F, Fintype.sum_option]
    have e (a) : A.label a = none ↔ a = A.atNode none :=
      ⟨A.root_unique a, by rintro rfl; exact A.idNode _⟩
    simp only [sum_filter, e, sum_ite_eq', mem_univ, ite_true]
  small x a h := by
    rcases A.short x a (mem_filter.mp h).2 with rfl | ⟨e,he⟩
    · exact ⟨.nil, by simp [walkLength]⟩
    · exact ⟨.cons e .nil, by simp [walkLength, he]⟩
  leave := reach_node A
  move := reach_between A
  lower x z hz p := by
    have h := walk_ge A p
    rwa [A.idNode, (mem_filter.mp hz).2, dist_start] at h
  cross x y hxy u hu z hz p := by
    have h := walk_ge A p
    rwa [(mem_filter.mp hu).2, (mem_filter.mp hz).2, dist_two _ _ _ _ _ _ hxy] at h }

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads
