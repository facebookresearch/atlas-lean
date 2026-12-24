/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.WilberInterleave
public import MathlibExt.ComputerScience.PreferredPaths
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Infix
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Zip

/-!
# Preferred-child changes in a reference BST

The number of switches between defined preferred children equals Wilber's
interleave bound. Counting the first setting at each node adds at most one per node.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths

open AccessModel
open scoped BigOperators

private def subtreeAt {α : Type} (t : BinaryTree α) : List Bool → BinaryTree α
  | [] => t
  | false :: a => subtreeAt t.left a
  | true :: a => subtreeAt t.right a

private theorem get_subtreeAt {α : Type} (t : BinaryTree α) (a b : List Bool) :
    (subtreeAt t a).get (addressIndex b) = t.get (addressIndex (a ++ b)) := by
  induction a generalizing t with
  | nil => rfl
  | cons d a ih =>
    cases d
    · rw [List.cons_append, subtreeAt, ih]
      cases t <;> simp only [BinaryTree.left, addressIndex, BinaryTree.get]
    · rw [List.cons_append, subtreeAt, ih]
      cases t <;> simp only [BinaryTree.right, addressIndex, BinaryTree.get]

private theorem mem_iff_exists_get {n : ℕ} (t : BinaryTree (Fin n)) (x : Fin n) :
    x ∈ t ↔ ∃ a, t.get (addressIndex a) = some x := by
  induction t with
  | nil => simp [BinaryTree.get]
  | node key left right ihl ihr =>
    rw [mem_node, ihl, ihr]
    constructor
    · rintro (⟨a, ha⟩ | rfl | ⟨a, ha⟩)
      · exact ⟨false :: a, ha⟩
      · exact ⟨[], rfl⟩
      · exact ⟨true :: a, ha⟩
    · rintro ⟨a, ha⟩
      cases a with
      | nil => exact Or.inr (Or.inl (Option.some.inj ha).symm)
      | cons d a => cases d
                    · exact Or.inl ⟨a, ha⟩
                    · exact Or.inr (Or.inr ⟨a, ha⟩)

private theorem mem_subtreeKeys_iff {n : ℕ} (t : BinaryTree (Fin n)) (a : List Bool)
    (x : Fin n) : x ∈ subtreeKeys t a ↔ x ∈ subtreeAt t a := by
  simp only [subtreeKeys, Set.mem_ofPred_eq, mem_iff_exists_get, get_subtreeAt]

private theorem subtreeAt_append {α : Type} (t : BinaryTree α) (a b : List Bool) :
    subtreeAt t (a ++ b) = subtreeAt (subtreeAt t a) b := by
  induction a generalizing t with
  | nil => rfl
  | cons d a ih => cases d <;> exact ih _

private theorem heapIndex_snoc (address : List Bool) (d : Bool) :
    heapIndex (address ++ [d]) = 2 * heapIndex address + (if d then 1 else 0) := by
  simp [heapIndex, List.foldl_append]

private theorem root_isSome_iff {α : Type} (t : BinaryTree α) :
    (t.get PosNum.one).isSome ↔ t ≠ .nil := by
  cases t <;> simp [BinaryTree.get]

private theorem left_ne_nil_of_internal {n : ℕ} {t : BinaryTree (Fin n)}
    (h : IsReferenceTree t) (a : List Bool) {k : Fin n} {l r : BinaryTree (Fin n)}
    (ht : subtreeAt t a = .node k l r) (hchildren : l ≠ .nil ∨ r ≠ .nil) : l ≠ .nil := by
  rcases hchildren with hl | hr
  · exact hl
  · have hr' : (t.get (addressIndex (a ++ [true]))).isSome := by
      rw [← List.append_nil (_ ++ _), ← get_subtreeAt, subtreeAt_append, ht]
      exact (root_isSome_iff r).2 hr
    have hle := (h.1 _).1 hr'
    rw [heapIndex_snoc] at hle
    have hl' := (h.1 (a ++ [false])).2 (by rw [heapIndex_snoc]; simp at hle ⊢; omega)
    rw [← List.append_nil (_ ++ _), ← get_subtreeAt, subtreeAt_append, ht] at hl'
    exact (root_isSome_iff l).1 hl'

private def adjacentCount {α : Type} (p : α × α → Bool) (states : List α) : ℕ :=
  (states.zip states.tail).countP p

private theorem adjacentCount_cons_cons {α : Type} (p : α × α → Bool) (a b : α)
    (l : List α) : adjacentCount p (a :: b :: l) =
      (if p (a, b) then 1 else 0) + adjacentCount p (b :: l) := by
  simp [adjacentCount, List.countP_cons, Nat.add_comm]

private theorem trace_count_eq {α β : Type} (f : α → Option β)
    (p : Option β × Option β → Bool) (hp : ∀ s, p (s, s) = false)
    (xs : List α) (init : Option β) :
    adjacentCount p (xs.inits.map (fun pref => (pref.filterMap f).getLast?.or init)) =
      adjacentCount p (init :: (xs.filterMap f).map some) := by
  induction xs generalizing init with
  | nil => simp [adjacentCount]
  | cons x xs ih =>
    have htrace :
        (x :: xs).inits.map (fun pref => (pref.filterMap f).getLast?.or init) =
          init :: (xs.inits.map (fun pref => (pref.filterMap f).getLast?.or ((f x).or init))) := by
      simp only [List.inits_cons, List.map_cons, List.filterMap_nil, List.getLast?_nil,
        Option.none_or, List.map_map]
      congr 1
      apply List.map_congr_left
      intro pref _
      cases h : f x <;> simp [h]
    rw [htrace]
    have hhead : xs.inits.map (fun pref => (pref.filterMap f).getLast?.or ((f x).or init)) =
        (f x).or init :: (xs.inits.tail.map (fun pref =>
          (pref.filterMap f).getLast?.or ((f x).or init))) := by
      cases xs <;> simp
    conv_lhs => rw [hhead, adjacentCount_cons_cons, ← hhead, ih]
    cases hx : f x
    · simp [hx, hp]
    · simp [hx, adjacentCount_cons_cons]; rfl

private theorem adjacentCount_map_const {α β : Type} (p : β × β → Bool) (b : β)
    (hb : p (b, b) = false) (xs : List α) : adjacentCount p (xs.map fun _ => b) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y xs => simpa [adjacentCount_cons_cons, hb] using ih

private theorem get_child {α : Type} (t : BinaryTree α) (a : List Bool) (d : Bool) :
    t.get (addressIndex (a ++ [d])) = (subtreeAt t (a ++ [d])).get PosNum.one := by
  simpa only [List.append_nil, addressIndex] using (get_subtreeAt t (a ++ [d]) []).symm

private theorem get_at_root {α : Type} {t u : BinaryTree α} (a : List Bool)
    (h : subtreeAt t a = u) : t.get (addressIndex a) = u.get PosNum.one := by
  simpa only [List.append_nil, addressIndex, h] using (get_subtreeAt t a []).symm

private theorem preferredSide_eq {n : ℕ} {t : BinaryTree (Fin n)} (a : List Bool)
    (xs : List (Fin n)) {k : Fin n} {l r : BinaryTree (Fin n)}
    (ht : subtreeAt t a = .node k l r) (ho : Ordered (.node k l r)) (hl : l ≠ .nil) :
    (preferredChild t xs a).map (fun child => child.getLastD false) =
      (interleaveLabels (.node k l r) xs).getLast? := by
  classical
  have hfilter : (fun x : Fin n => decide (x ∈ subtreeKeys t a)) =
      (contains · (.node k l r)) := by
    funext x
    rw [Bool.eq_iff_iff, decide_eq_true_eq, contains_eq_true_iff ho, mem_subtreeKeys_iff, ht]
  have hlast : mostRecent t xs a = (xs.filter (contains · (.node k l r))).getLast? := by
    rw [mostRecent, hfilter, List.getLast?_filter]
  have hleft (x : Fin n) : x ∈ leftRegion t a ↔ x = k ∨ x ∈ l := by
    simp only [leftRegion, Set.mem_union, Set.mem_ofPred_eq, mem_subtreeKeys_iff,
      subtreeAt_append, ht, subtreeAt, BinaryTree.left]
    rw [get_at_root a ht]
    simp [eq_comm, BinaryTree.get]
  have hinternal : l ≠ .nil ∨ r ≠ .nil := Or.inl hl
  simp only [interleaveLabels, List.getLast?_map, ← hlast, preferredChild, get_child,
    subtreeAt_append, ht, subtreeAt, BinaryTree.left, BinaryTree.right, root_isSome_iff,
    ite_eq_left hinternal]
  cases hm : mostRecent t xs a with
  | none => rfl
  | some x =>
    have hx := (List.mem_filter.mp (List.mem_of_getLast? (hlast.symm.trans hm))).2
    have hmem := (contains_eq_true_iff ho).1 hx
    have hleft' : x ∈ leftRegion t a ↔ x ∉ r := by
      rw [hleft]
      constructor
      · rintro (rfl | hxl) hxr
        · exact (lt_irrefl _) (all_iff_forall_mem.1 ho.2.2.2 _ hxr)
        · exact (lt_asymm (all_iff_forall_mem.1 ho.2.2.1 _ hxl))
            (all_iff_forall_mem.1 ho.2.2.2 _ hxr)
      · intro hxr
        rcases mem_node.1 hmem with hxl | he | hr
        · exact Or.inr hxl
        · exact Or.inl he
        · exact (hxr hr).elim
    by_cases hr : x ∈ r
    · have hrne : r ≠ .nil := fun he => mem_nil.1 (he ▸ hr)
      simp [hleft', hr, hrne, (contains_eq_true_iff ho.2.1).2 hr]
    · have hfalse : contains x r = false := Bool.eq_false_iff.2
        (fun he => hr ((contains_eq_true_iff ho.2.1).1 he))
      simp [hleft', hr, hl, hfalse]

private def changed (first : Bool) (p : Option Bool × Option Bool) : Bool :=
  p.2.isSome && (first || p.1.isSome) && p.1 != p.2

private theorem compressed_count (first : Bool) (labels : List Bool) :
    adjacentCount (changed first) (none :: labels.map some) =
      adjacentCount (fun p => p.1 != p.2) labels + (if first && !labels.isEmpty then 1 else 0) := by
  have hmap : adjacentCount (changed first) (labels.map some) =
      adjacentCount (fun p => p.1 != p.2) labels := by
    simp [adjacentCount, ← List.map_tail, List.zip_map, List.countP_map, Function.comp_def,
      Prod.map, changed, bne]
  cases labels with
  | nil => simp [adjacentCount]
  | cons b bs =>
    rw [List.map_cons, adjacentCount_cons_cons, ← List.map_cons, hmap]
    simp [changed, Nat.add_comm]

private theorem node_count {n : ℕ} {t : BinaryTree (Fin n)}
    (h : IsReferenceTree t) (a : List Bool) (xs : List (Fin n))
    {k : Fin n} {l r : BinaryTree (Fin n)}
    (ht : subtreeAt t a = .node k l r) (ho : Ordered (.node k l r)) (first : Bool) :
    let count := adjacentCount (changed first)
      (xs.inits.map fun pref => (preferredChild t pref a).map (fun child => child.getLastD false))
    let alternations := interleaveAlternations (.node k l r) xs
    alternations ≤ count ∧ count ≤ alternations + (if first then 1 else 0) := by
  dsimp only
  by_cases hchildren : l ≠ .nil ∨ r ≠ .nil
  · simp_rw [preferredSide_eq a _ ht ho (left_ne_nil_of_internal h a ht hchildren)]
    let label (x : Fin n) := if contains x (.node k l r) then some (contains x r) else none
    have hfilter (pref : List (Fin n)) : interleaveLabels (.node k l r) pref =
        pref.filterMap label := by
      induction pref with
      | nil => rfl
      | cons x pref ih =>
        cases hc : contains x (.node k l r) <;> simp [label, interleaveLabels, hc] at ih ⊢ <;>
          simp [ih]
    have htrace := trace_count_eq label (changed first) (by intro s; simp [changed]) xs none
    simp only [Option.or_none] at htrace
    simp_rw [hfilter]
    rw [htrace, ← hfilter, compressed_count]
    have he : interleaveAlternations (.node k l r) xs =
        adjacentCount (fun p => p.1 != p.2) (interleaveLabels (.node k l r) xs) := rfl
    rw [he]
    cases first
    · simp
    · simp; split <;> omega
  · have hl : l = .nil := by simpa using fun h => hchildren (Or.inl h)
    have hr : r = .nil := by simpa using fun h => hchildren (Or.inr h)
    subst l r
    simp only [preferredChild, get_child, subtreeAt_append, ht, subtreeAt, BinaryTree.left,
      BinaryTree.right, BinaryTree.get, Option.isSome_none, Bool.false_eq_true, or_self,
      ↓reduceIte, Option.map_none]
    rw [adjacentCount_map_const _ _ (by rfl)]
    have he : interleaveAlternations (.node k .nil .nil) xs = 0 := by
      change adjacentCount _ ((xs.filter (contains · (.node k .nil .nil))).map (fun _ => false)) = 0
      exact adjacentCount_map_const _ _ rfl _
    simp [he]

private theorem count_sum_inorder {n : ℕ} {t : BinaryTree (Fin n)} (h : IsReferenceTree t)
    (xs : List (Fin n)) (address : Fin n → List Bool)
    (haddress : ∀ k, t.get (addressIndex (address k)) = some k) (first : Bool)
    (u : BinaryTree (Fin n)) (a : List Bool) (ht : subtreeAt t a = u) (ho : Ordered u) :
    let count := ((inorder u).map (fun k => adjacentCount (changed first)
      (xs.inits.map (fun pref =>
        (preferredChild t pref (address k)).map (fun child => child.getLastD false))))).sum
    interleaveSum xs u ≤ count ∧
      count ≤ interleaveSum xs u + (if first then u.numNodes else 0) := by
  induction u generalizing a with
  | nil => simp [interleaveSum, BinaryTree.numNodes]
  | node k l r ihl ihr =>
    have hk : t.get (addressIndex a) = some k := get_at_root a ht
    have ea : address k = a := (h.2.1 k).unique (haddress k) hk
    have hl : subtreeAt t (a ++ [false]) = l := by rw [subtreeAt_append, ht]; rfl
    have hr : subtreeAt t (a ++ [true]) = r := by rw [subtreeAt_append, ht]; rfl
    have hleft := ihl _ hl ho.1
    have hright := ihr _ hr ho.2.1
    have hroot := node_count h a xs ht ho first
    simp only [inorder_node, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      interleaveSum, BinaryTree.numNodes, ea]
    dsimp only at hleft hright hroot
    cases first <;> simp at hleft hright hroot ⊢ <;> omega

/-- **Preferred-child changes are counted by the interleave bound.** Fix a complete reference
BST on the `n > 0` keys `Fin n`, with levels filled from left to right. The root of a subtree
counts on its left side, and a leaf has no preferred child. Starting with the empty history,
add the requests in order, and track the preferred child at each key's address. The address
is read from the key's unique preferred path after all requests. The total number of switches
between different defined preferred children is Wilber's interleave bound. Counting also
the first setting of each preferred child gives a total between the bound and the bound plus `n`.

Source: Erik D. Demaine, Dion Harmon, John Iacono, Mihai Pătraşcu, "Dynamic Optimality—Almost",
SIAM Journal on Computing 37(1) (2007); FOCS (2004) (not read; unverified). -/
public theorem preferredChildChanges_eq_interleave {n : ℕ} (reference : AccessModel.Tree n)
    (h : IsReferenceTree reference.tree) (requests : List (Fin n)) :
    let cover := (preferredPaths_partition_and_length reference.tree h requests requests.length).1
    let address := fun k : Fin n => (cover k).exists.choose_spec.2.choose
    let count := fun first : Bool => ∑ k : Fin n,
      let states := requests.inits.map fun pref =>
        (preferredChild reference.tree pref (address k)).map (fun child => child.getLastD false)
      (states.zip states.tail).countP (fun p => p.2.isSome && (first || p.1.isSome) && p.1 != p.2)
    count false = (interleave_bound reference).1 requests ∧
      (interleave_bound reference).1 requests ≤ count true ∧
      count true ≤ (interleave_bound reference).1 requests + n := by
  classical
  intro cover address count
  have haddress (k : Fin n) : reference.tree.get (addressIndex (address k)) = some k :=
    (cover k).exists.choose_spec.2.choose_spec.2
  have huniv : (inorder reference.tree).toFinset = Finset.univ := by
    ext k
    simp [mem_inorder, reference.full]
  have hnodes : reference.tree.numNodes = n := by
    rw [numNodes_eq_length_inorder, ← List.toFinset_card_of_nodup (inorder_nodup reference.ordered),
      huniv, Finset.card_univ, Fintype.card_fin]
  have hb := (interleave_bound reference).2 requests
  have hcount (first : Bool) :
      (interleave_bound reference).1 requests ≤ count first ∧
        count first ≤ (interleave_bound reference).1 requests + (if first then n else 0) := by
    rw [hb]
    dsimp only [count]
    rw [← huniv, List.sum_toFinset _ (inorder_nodup reference.ordered)]
    have hsum := count_sum_inorder h requests address haddress first
      reference.tree [] rfl reference.ordered
    dsimp only at hsum
    rw [hnodes] at hsum
    exact hsum
  obtain ⟨h₁, h₂⟩ := hcount false
  exact ⟨le_antisymm (by simpa using h₂) h₁, by simpa using hcount true⟩

end Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths
