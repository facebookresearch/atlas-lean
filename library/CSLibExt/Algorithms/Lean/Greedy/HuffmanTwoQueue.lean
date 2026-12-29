/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Huffman/Huffman.thy` (Archive of Formal Proofs, entry `Huffman`,
https://www.isa-afp.org/entries/Huffman.html):
Copyright (c) Jasmin Christian Blanchette. All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Jasmin Christian Blanchette
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.Queue.Peek
public import CSLibExt.Algorithms.Lean.Greedy.HuffmanPrefixFree

import all Init.Data.Queue

/-!
# The two-queue Huffman construction

When the input weights already arrive in nondecreasing order, Huffman's algorithm does not
need a priority queue. One FIFO queue holds the unmerged leaves and another holds merged
trees in creation order. The merged queue stays sorted on its own, so each step only has to
compare the two heads.

This file implements that construction over ATLAS's `HuffmanTree`. Work items cache their
weights, since recomputing `HuffmanTree.totalWeight` at every comparison would traverse the
merged trees and lose the point of the algorithm. Correctness produces a
`HuffmanWeightTree.MergeTrace`, which lets the existing optimality proof do the mathematical
work instead of introducing a second tree representation.

The construction does not validate sortedness or distinctness at runtime. Sortedness is a
hypothesis of the correctness theorems, while duplicate symbols are allowed for
weighted-path-length optimality and ruled out only where an emitted code needs them
distinct. On a weight tie between the heads, the merged tree is taken first; this differs
from the heap construction, whose serial numbers put leaves first.

Source: J. van Leeuwen, "On the Construction of Huffman Trees", *Automata, Languages and
Programming* (ICALP 1976), Edinburgh University Press, 1976. The two-queue description also
appears in D. E. Knuth, *The Art of Computer Programming*, Volume 3, 2nd edition, p. 404,
as cited by Blanchette's Archive of Formal Proofs entry. The threshold invariant and the
merge-trace formulation are derived here.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean

universe u

namespace HuffmanTwoQueue

variable {α : Type u}

/-- A Huffman tree together with its cached total weight. The proof field says that the
cache is honest, so comparisons never traverse the tree. -/
structure Item (α : Type u) where
  /-- The cached total weight of `tree`. -/
  weight : Nat
  /-- The coding tree carried by this work item. -/
  tree : HuffmanTree α
  /-- The cached weight equals the tree's total weight. -/
  weight_eq : weight = tree.totalWeight

/-- Work items are sorted when their cached weights are nondecreasing. -/
abbrev Sorted (items : List (Item α)) : Prop :=
  items.Pairwise (fun a b => a.weight ≤ b.weight)

/-- The leaf work item for a symbol-weight pair. -/
def leaf (pair : α × Nat) : Item α :=
  ⟨pair.2, .leaf pair.1 pair.2, rfl⟩

/-- Merge two work items, caching the sum of their weights. -/
def merge (a b : Item α) : Item α :=
  ⟨a.weight + b.weight, .fork a.tree b.tree, by
    simp [HuffmanTree.totalWeight, a.weight_eq, b.weight_eq]⟩

@[simp] theorem weight_merge (a b : Item α) : (merge a b).weight = a.weight + b.weight := rfl
@[simp] theorem tree_merge (a b : Item α) :
    (merge a b).tree = .fork a.tree b.tree := rfl

/-- The weighted leaves of a forest of work items, in forest order. -/
def forestLeaves (items : List (Item α)) : List (α × Nat) :=
  items.flatMap fun item => item.tree.weightedLeaves

/-- The sum of the weighted path lengths already present in a forest. -/
def forestCost (items : List (Item α)) : Nat :=
  (items.map fun item => item.tree.weightedPathLength).sum

/-- The real weights of a forest, in the form `MergeTrace` expects. -/
def forestWeights (items : List (Item α)) : Multiset Real :=
  items.map fun item => (item.weight : Real)

private theorem sorted_tail {a : Item α} {items : List (Item α)}
    (h : Sorted (a :: items)) : Sorted items :=
  (List.pairwise_cons.mp h).2

private theorem head_le_of_sorted {a : Item α} {items : List (Item α)}
    (h : Sorted (a :: items)) : ∀ x ∈ items, a.weight ≤ x.weight :=
  (List.pairwise_cons.mp h).1

private theorem sorted_append_singleton {items : List (Item α)} {a : Item α}
    (h : Sorted items) (hle : ∀ x ∈ items, x.weight ≤ a.weight) :
    Sorted (items ++ [a]) := by
  unfold Sorted
  rw [List.pairwise_append]
  exact ⟨h, by simp, fun x hx y hy => by
    simp only [List.mem_singleton] at hy
    subst hy
    exact hle x hx⟩

/-- Remove a lightest item from the heads of the leaf list and the merged queue. The
merged queue is normalized first, and the normalized queue is retained even when a leaf
wins, so the same reversal is never repeated. A merged tree wins a weight tie. -/
def takeMin (leaves : List (Item α)) (q : Std.Queue (Item α)) :
    Option (Item α × List (Item α) × Std.Queue (Item α)) :=
  let q := Queue.normalize q
  match leaves, q.dList with
  | [], [] => none
  | x :: xs, [] => some (x, xs, q)
  | [], y :: ys => some (y, [], ⟨q.eList, ys⟩)
  | x :: xs, y :: ys =>
      if y.weight ≤ x.weight then some (y, x :: xs, ⟨q.eList, ys⟩)
      else some (x, xs, q)

/-- The modeled cost of one two-queue extraction: any queue reversal, plus one unit for
inspecting and comparing the heads. -/
def takeMinCost (q : Std.Queue (Item α)) : Nat :=
  Queue.Amortized.normalizeCost q + 1

private theorem takeMin_spec {leaves : List (Item α)} {q : Std.Queue (Item α)}
    (hl : Sorted leaves) (hq : Sorted (Queue.contents q))
    (hne : leaves ++ Queue.contents q ≠ []) :
    ∃ a leaves' q', takeMin leaves q = some (a, leaves', q') ∧
      (leaves ++ Queue.contents q).Perm (a :: (leaves' ++ Queue.contents q')) ∧
      (∀ x ∈ leaves' ++ Queue.contents q', a.weight ≤ x.weight) ∧
      Sorted leaves' ∧ Sorted (Queue.contents q') ∧
      (∀ x ∈ Queue.contents q', x ∈ Queue.contents q) ∧
      takeMinCost q + Queue.Amortized.potential q' ≤
        Queue.Amortized.potential q + 1 := by
  set r := Queue.normalize q with hr
  have hcontents : Queue.contents r = Queue.contents q := Queue.contents_normalize q
  have hq' : Sorted (Queue.contents r) := hcontents.symm ▸ hq
  have hpot : Queue.Amortized.normalizeCost q + Queue.Amortized.potential r =
      Queue.Amortized.potential q := Queue.Amortized.normalizeCost_add_potential q
  cases leaves with
  | nil =>
      cases hd : r.dList with
      | nil =>
          exfalso
          apply hne
          have hnil : Queue.contents r = [] := by
            unfold Queue.contents
            rw [hd]
            cases he : r.eList with
            | nil => rfl
            | cons x xs =>
                -- A normalized queue with no dequeue list has no enqueue list either:
                -- normalization would have reversed a nonempty one.
                exfalso
                have hlen := Queue.eList_normalize_length_le q
                have hcost := hpot
                unfold r at hd he
                cases q with
                | mk e d =>
                    cases d with
                    | nil => simp [Queue.normalize] at he
                    | cons y ys => simp [Queue.normalize] at hd
          simp [← hcontents, hnil]
      | cons y ys =>
          refine ⟨y, [], ⟨r.eList, ys⟩, ?_, ?_, ?_, by simp, ?_, ?_, ?_⟩
          · simp [takeMin, r, hd]
          · have hcr : Queue.contents r = y :: (ys ++ r.eList.reverse) := by
              simp [Queue.contents, hd]
            simp only [List.nil_append]
            rw [← hcontents, hcr]
            rfl
          · intro x hx
            have hcr : Queue.contents r = y :: (ys ++ r.eList.reverse) := by
              simp [Queue.contents, hd]
            rw [hcr] at hq'
            exact head_le_of_sorted hq' x (by simpa [Queue.contents] using hx)
          · have hcr : Queue.contents r = y :: (ys ++ r.eList.reverse) := by
              simp [Queue.contents, hd]
            rw [hcr] at hq'
            simpa [Queue.contents] using sorted_tail hq'
          · intro x hx
            rw [← hcontents]
            have hcr : Queue.contents r = y :: (ys ++ r.eList.reverse) := by
              simp [Queue.contents, hd]
            rw [hcr]
            exact List.mem_cons_of_mem _ (by simpa [Queue.contents] using hx)
          · unfold takeMinCost Queue.Amortized.potential at *
            simp only
            omega
  | cons x xs =>
      cases hd : r.dList with
      | nil =>
          have hnil : Queue.contents r = [] := by
            unfold Queue.contents
            rw [hd]
            cases he : r.eList with
            | nil => rfl
            | cons a as =>
                exfalso
                unfold r at hd he
                cases q with
                | mk e d =>
                    cases d with
                    | nil => simp [Queue.normalize] at he
                    | cons y ys => simp [Queue.normalize] at hd
          refine ⟨x, xs, r, ?_, ?_, ?_, sorted_tail hl, hq', ?_, ?_⟩
          · simp [takeMin, r, hd]
          · simp [← hcontents, hnil]
          · intro a ha
            rw [hnil, List.append_nil] at ha
            exact head_le_of_sorted hl a ha
          · intro a ha
            rw [hnil] at ha; exact absurd ha (by simp)
          · unfold takeMinCost
            omega
      | cons y ys =>
          have hcr : Queue.contents r = y :: (ys ++ r.eList.reverse) := by
            simp [Queue.contents, hd]
          by_cases hle : y.weight ≤ x.weight
          · refine ⟨y, x :: xs, ⟨r.eList, ys⟩, ?_, ?_, ?_, hl, ?_, ?_, ?_⟩
            · simp [takeMin, r, hd, hle]
            · rw [← hcontents, hcr]
              show ((x :: xs) ++ y :: (ys ++ r.eList.reverse)).Perm _
              simpa [Queue.contents] using
                (List.perm_middle (l₁ := x :: xs) (a := y) (l₂ := ys ++ r.eList.reverse))
            · intro a ha
              simp only [List.mem_append, List.mem_cons] at ha
              rcases ha with (rfl | ha) | ha
              · exact hle
              · exact hle.trans (head_le_of_sorted hl a ha)
              · rw [hcr] at hq'
                exact head_le_of_sorted hq' a (by simpa [Queue.contents] using ha)
            · rw [hcr] at hq'
              simpa [Queue.contents] using sorted_tail hq'
            · intro a ha
              rw [← hcontents, hcr]
              exact List.mem_cons_of_mem _ (by simpa [Queue.contents] using ha)
            · unfold takeMinCost Queue.Amortized.potential at *
              simp only
              omega
          · refine ⟨x, xs, r, ?_, ?_, ?_, sorted_tail hl, hq', ?_, ?_⟩
            · simp [takeMin, r, hd, hle]
            · simp [← hcontents]
            · intro a ha
              simp only [List.mem_append] at ha
              rcases ha with ha | ha
              · exact head_le_of_sorted hl a ha
              · rw [hcr] at ha hq'
                cases ha with
                | head => omega
                | tail _ ha => have := head_le_of_sorted hq' a ha; omega
            · intro a ha; rwa [hcontents] at ha
            · unfold takeMinCost; omega

/-- Run a bounded number of two-queue merge steps. With no fuel left, the function takes a
lightest remaining item; the correctness theorem supplies enough fuel that exactly one item
remains at that point. -/
def runFuel : Nat → List (Item α) → Std.Queue (Item α) → Option (Item α)
  | 0, leaves, q => (takeMin leaves q).map fun result => result.1
  | n + 1, leaves, q =>
      match takeMin leaves q with
      | some (a, leaves₁, q₁) =>
          match takeMin leaves₁ q₁ with
          | some (b, leaves₂, q₂) => runFuel n leaves₂ (q₂.enqueue (merge a b))
          | none => none
      | none => none

/-- The modeled cost of a bounded two-queue run. Each extraction charges for its queue
reversal and head comparison, and each merge charges one additional unit for forming and
enqueueing the merged item. -/
def costFuel : Nat → List (Item α) → Std.Queue (Item α) → Nat
  | 0, _, q => takeMinCost q
  | n + 1, leaves, q =>
      match takeMin leaves q with
      | some (a, leaves₁, q₁) =>
          takeMinCost q +
            match takeMin leaves₁ q₁ with
            | some (b, leaves₂, q₂) =>
                takeMinCost q₁ + 1 + costFuel n leaves₂ (q₂.enqueue (merge a b))
            | none => 0
      | none => 0

/-- The invariant that makes the merged queue sorted without insertions. Every remaining
item weighs at least `m`, the second minimum removed at the previous step, while every
merged item weighs at most `2 * m`. The next merge therefore belongs at the back. -/
def Invariant (m : Nat) (leaves : List (Item α)) (q : Std.Queue (Item α)) : Prop :=
  Sorted leaves ∧ Sorted (Queue.contents q) ∧
    (∀ x ∈ leaves ++ Queue.contents q, m ≤ x.weight) ∧
    (∀ x ∈ Queue.contents q, x.weight ≤ 2 * m)

private theorem forestWeights_perm {items items' : List (Item α)}
    (h : items.Perm items') : forestWeights items = forestWeights items' :=
  Multiset.coe_eq_coe.mpr (h.map _)

private theorem forestLeaves_perm {items items' : List (Item α)}
    (h : items.Perm items') : (forestLeaves items).Perm (forestLeaves items') :=
  h.flatMap fun _ _ => List.Perm.rfl

private theorem forestCost_perm {items items' : List (Item α)}
    (h : items.Perm items') : forestCost items = forestCost items' :=
  (h.map _).sum_eq

private theorem runFuel_spec : ∀ (n m : Nat) (leaves : List (Item α))
    (q : Std.Queue (Item α)), (leaves ++ Queue.contents q).length = n + 1 →
    Invariant m leaves q →
    ∃ item cost, runFuel n leaves q = some item ∧
      HuffmanWeightTree.MergeTrace (forestWeights (leaves ++ Queue.contents q)) cost ∧
      (item.tree.weightedPathLength : Real) =
        forestCost (leaves ++ Queue.contents q) + cost ∧
      item.tree.weightedLeaves.Perm (forestLeaves (leaves ++ Queue.contents q)) ∧
      costFuel n leaves q ≤ 4 * n + Queue.Amortized.potential q + 1 := by
  intro n
  induction n with
  | zero =>
      intro m leaves q hlen hinv
      obtain ⟨hl, hq, _, _⟩ := hinv
      obtain ⟨a, leaves', q', htake, hperm, _, _, _, _, hcost⟩ :=
        takeMin_spec hl hq (by intro h; rw [h] at hlen; simp at hlen)
      have hrem : leaves' ++ Queue.contents q' = [] := by
        have h := hperm.length_eq
        rw [hlen] at h
        simp at h
        simp [h.1, h.2]
      refine ⟨a, 0, by simp [runFuel, htake], ?_, ?_, ?_, ?_⟩
      · rw [forestWeights_perm hperm, hrem]
        simpa [forestWeights] using
          HuffmanWeightTree.MergeTrace.singleton (a.weight : Real)
      · rw [forestCost_perm hperm, hrem]
        simp [forestCost]
      · have h := forestLeaves_perm hperm
        rw [hrem] at h
        simpa [forestLeaves] using h.symm
      · simp [costFuel, takeMinCost] at hcost ⊢
        omega
  | succ n ih =>
      intro m leaves q hlen hinv
      obtain ⟨hl, hq, hlower, hcombined⟩ := hinv
      obtain ⟨a, leaves₁, q₁, htake₁, hperm₁, hmin₁, hl₁, hq₁, hsub₁, hcost₁⟩ :=
        takeMin_spec hl hq (by intro h; rw [h] at hlen; simp at hlen)
      have hlen₁ : (leaves₁ ++ Queue.contents q₁).length = n + 1 := by
        have h := hperm₁.length_eq
        rw [hlen] at h
        simp at h ⊢
        omega
      obtain ⟨b, leaves₂, q₂, htake₂, hperm₂, hmin₂, hl₂, hq₂, hsub₂, hcost₂⟩ :=
        takeMin_spec hl₁ hq₁ (by intro h; rw [h] at hlen₁; simp at hlen₁)
      have hlen₂ : (leaves₂ ++ Queue.contents q₂).length = n := by
        have h := hperm₂.length_eq
        rw [hlen₁] at h
        simp at h ⊢
        omega
      set u := merge a b with hu
      set rest := leaves₂ ++ Queue.contents q₂ with hrest
      have ha_mem : a ∈ leaves ++ Queue.contents q := hperm₁.symm.subset (by simp)
      have hb_mem₁ : b ∈ leaves₁ ++ Queue.contents q₁ := hperm₂.symm.subset (by simp)
      have hb_mem : b ∈ leaves ++ Queue.contents q :=
        hperm₁.symm.subset (List.mem_cons_of_mem a hb_mem₁)
      have hma : m ≤ a.weight := hlower a ha_mem
      have hmb : m ≤ b.weight := hlower b hb_mem
      have hab : a.weight ≤ b.weight := hmin₁ b hb_mem₁
      have hsub : ∀ x ∈ Queue.contents q₂, x ∈ Queue.contents q :=
        fun x hx => hsub₁ x (hsub₂ x hx)
      have hinv' : Invariant b.weight leaves₂ (q₂.enqueue u) := by
        refine ⟨hl₂, ?_, ?_, ?_⟩
        · rw [Queue.contents_enqueue]
          apply sorted_append_singleton hq₂
          intro x hx
          have hxu := hcombined x (hsub x hx)
          simp only [hu, weight_merge]
          omega
        · intro x hx
          rw [Queue.contents_enqueue] at hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | hx | rfl
          · exact hmin₂ x (by simp [hrest, hx])
          · exact hmin₂ x (by simp [hrest, hx])
          · simp [hu]
        · intro x hx
          rw [Queue.contents_enqueue] at hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · have hxu := hcombined x (hsub x hx); omega
          · simp [hu]; omega
      have hlen' : (leaves₂ ++ Queue.contents (q₂.enqueue u)).length = n + 1 := by
        rw [Queue.contents_enqueue]
        have hlen2 : leaves₂.length + (Queue.contents q₂).length = n := by
          rw [hrest] at hlen₂
          simpa [List.length_append] using hlen₂
        simp only [List.length_append, List.length_singleton]
        omega
      obtain ⟨item, tailCost, hrun, htrace, hcostEq, hleaves, hcost⟩ :=
        ih b.weight leaves₂ (q₂.enqueue u) hlen' hinv'
      have hnew_perm : (leaves₂ ++ Queue.contents (q₂.enqueue u)).Perm (u :: rest) := by
        rw [Queue.contents_enqueue]
        show (leaves₂ ++ (Queue.contents q₂ ++ [u])).Perm (u :: rest)
        rw [← List.append_assoc, ← hrest]
        exact List.perm_append_comm
      have hold_perm : (leaves ++ Queue.contents q).Perm (a :: b :: rest) :=
        hperm₁.trans (List.Perm.cons a hperm₂)
      refine ⟨item, a.weight + b.weight + tailCost, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [runFuel, htake₁, htake₂]
        rw [← hu]
        exact hrun
      · rw [forestWeights_perm hold_perm]
        have htail : HuffmanWeightTree.MergeTrace
            ((u.weight : Real) ::ₘ forestWeights rest) tailCost := by
          rw [forestWeights_perm hnew_perm] at htrace
          simpa [forestWeights] using htrace
        have hmerge := HuffmanWeightTree.MergeTrace.merge
          (least := (a.weight : Real)) (next := (b.weight : Real))
          (rest := forestWeights rest) (tailCost := tailCost)
          (by exact_mod_cast hab)
          (by
            intro w hw
            simp only [forestWeights, Multiset.mem_coe, List.mem_map] at hw
            obtain ⟨x, hx, rfl⟩ := hw
            exact_mod_cast hmin₂ x hx)
          (by
            have hwu : (u.weight : Real) = a.weight + b.weight := by
              simp [hu]
            rwa [hwu] at htail)
        simpa [forestWeights, add_assoc] using hmerge
      · rw [forestCost_perm hnew_perm] at hcostEq
        rw [forestCost_perm hold_perm]
        simp only [forestCost, List.map_cons, List.sum_cons] at hcostEq ⊢
        have huCost : u.tree.weightedPathLength =
            a.tree.weightedPathLength + b.tree.weightedPathLength + a.weight + b.weight := by
          simp [hu, HuffmanTree.weightedPathLength, a.weight_eq, b.weight_eq]
        rw [huCost] at hcostEq
        push_cast at hcostEq ⊢
        linarith
      · have hnew := forestLeaves_perm hnew_perm
        have hold := forestLeaves_perm hold_perm
        refine (hleaves.trans hnew).trans ?_
        refine List.Perm.trans ?_ hold.symm
        simp only [forestLeaves, List.flatMap_cons, hu, tree_merge,
          HuffmanTree.weightedLeaves]
        rw [List.append_assoc]
      · have hcostEq' : costFuel (n + 1) leaves q =
            takeMinCost q + (takeMinCost q₁ + 1 +
              costFuel n leaves₂ (q₂.enqueue u)) := by
          simp only [costFuel, htake₁, htake₂]
          rw [← hu]
        rw [hcostEq']
        have hpot : Queue.Amortized.potential (q₂.enqueue u) =
            Queue.Amortized.potential q₂ + 1 := by
          simp [Queue.Amortized.potential, Std.Queue.enqueue]
        omega

/-- **The two-queue Huffman construction.** The input is a list of symbol-weight pairs,
turned into leaf work items in input order; the correctness theorems assume that the weights
are nondecreasing. The function performs $n - 1$ merge steps for an input of length $n$,
each step taking the two lightest queue heads and enqueueing their merge, and returns the
remaining tree. Empty input returns no tree. -/
def huffmanTwoQueue (input : List (α × Nat)) : Option (HuffmanTree α) :=
  (runFuel (input.length - 1) (input.map leaf) Std.Queue.empty).map Item.tree

/-- **Modeled cost of the two-queue Huffman construction.** This counter charges queue
reversals, head comparisons, merges, and enqueues for `huffmanTwoQueue`. It excludes
sorting, building the input list and its leaf items, allocation, and compiler time. -/
def huffmanTwoQueueCost (input : List (α × Nat)) : Nat :=
  costFuel (input.length - 1) (input.map leaf) Std.Queue.empty

private theorem sorted_leaf_map {input : List (α × Nat)}
    (h : input.Pairwise (fun a b => a.2 ≤ b.2)) : Sorted (input.map leaf) := by
  unfold Sorted
  rw [List.pairwise_map]
  exact h.imp_of_mem fun _ _ hle => hle

private theorem forestLeaves_leaf_map (input : List (α × Nat)) :
    forestLeaves (input.map leaf) = input := by
  induction input with
  | nil => rfl
  | cons pair input ih =>
      change pair :: forestLeaves (input.map leaf) = pair :: input
      rw [ih]

private theorem forestCost_leaf_map (input : List (α × Nat)) :
    forestCost (input.map leaf) = 0 := by
  induction input with
  | nil => rfl
  | cons pair input ih => simpa [forestCost, leaf, HuffmanTree.weightedPathLength] using ih

private theorem forestWeights_leaf_map (input : List (α × Nat)) :
    forestWeights (input.map leaf) =
      (input.map (fun pair => (pair.2 : Real)) : Multiset Real) := by
  simp [forestWeights, leaf, List.map_map, Function.comp_def]

/-- The full specification of the two-queue run on sorted nonempty input: it succeeds, its
tree is admissible, its weighted path length is certified by a two-minimum merge trace, and
its modeled cost is linear. -/
theorem huffmanTwoQueue_spec {input : List (α × Nat)}
    (hsorted : input.Pairwise (fun a b => a.2 ≤ b.2)) (hne : input ≠ []) :
    ∃ tree, huffmanTwoQueue input = some tree ∧ tree.Admissible input ∧
      HuffmanWeightTree.MergeTrace
        (input.map (fun pair => (pair.2 : Real)) : Multiset Real)
        tree.weightedPathLength ∧
      huffmanTwoQueueCost input ≤ 4 * input.length + 1 := by
  have hlen : ((input.map leaf) ++ Queue.contents (Std.Queue.empty : Std.Queue (Item α))).length =
      (input.length - 1) + 1 := by
    cases input with
    | nil => exact absurd rfl hne
    | cons pair input => simp
  obtain ⟨item, cost, hrun, htrace, hcostEq, hleaves, hcost⟩ :=
    runFuel_spec (input.length - 1) 0 (input.map leaf) Std.Queue.empty hlen
      ⟨sorted_leaf_map hsorted, by simp, by simp, by simp⟩
  simp only [Queue.contents_empty, List.append_nil] at htrace hcostEq hleaves
  refine ⟨item.tree, by simp [huffmanTwoQueue, hrun], ?_, ?_, ?_⟩
  · change item.tree.weightedLeaves.Perm input
    rwa [forestLeaves_leaf_map] at hleaves
  · rw [forestWeights_leaf_map] at htrace
    rw [forestCost_leaf_map] at hcostEq
    simp only [Nat.cast_zero, zero_add] at hcostEq
    rwa [hcostEq]
  · unfold huffmanTwoQueueCost
    cases input with
    | nil => exact absurd rfl hne
    | cons pair input =>
        simp only [List.length_cons, Nat.add_sub_cancel, List.map_cons] at hcost ⊢
        have hpot : Queue.Amortized.potential (Std.Queue.empty : Std.Queue (Item α)) = 0 := rfl
        rw [hpot] at hcost
        omega

/-- **The two-queue construction is optimal.** For a nonempty list of symbol-weight pairs
whose weights are nondecreasing, the two-queue Huffman construction succeeds with a tree
whose weighted leaves are a permutation of the input, and no admissible tree has smaller
weighted path length. Its modeled cost is at most $4n + 1$ for $n$ input pairs, queue
reversals included. -/
theorem huffmanTwoQueue_correct {input : List (α × Nat)}
    (hsorted : input.Pairwise (fun a b => a.2 ≤ b.2)) (hne : input ≠ []) :
    ∃ tree, huffmanTwoQueue input = some tree ∧ tree.Admissible input ∧
      (∀ competitor : HuffmanTree α, competitor.Admissible input →
        tree.weightedPathLength ≤ competitor.weightedPathLength) ∧
      huffmanTwoQueueCost input ≤ 4 * input.length + 1 := by
  obtain ⟨tree, hresult, hadm, htrace, hcost⟩ := huffmanTwoQueue_spec hsorted hne
  exact ⟨tree, hresult, hadm,
    fun competitor hcomp => huffman_optimal_of_mergeTrace htrace hcomp, hcost⟩

/-- **Linear cost of two-queue Huffman coding.** For a nonempty list of $n$ symbol-weight
pairs with nondecreasing weights, the modeled cost of the two-queue construction is at most
$4n + 1$. The counter includes every queue reversal; sorting and input construction are
outside the model. -/
theorem huffmanTwoQueueCost_linear {input : List (α × Nat)}
    (hsorted : input.Pairwise (fun a b => a.2 ≤ b.2)) (hne : input ≠ []) :
    huffmanTwoQueueCost input ≤ 4 * input.length + 1 :=
  (huffmanTwoQueue_spec hsorted hne).choose_spec.2.2.2

/-- **Two-queue Huffman codes beat every prefix-free code.** With distinct symbols, the
tree built from nonempty sorted input has weighted path length at most the cost of every
binary code that is prefix-free on the input's symbols. -/
theorem huffmanTwoQueue_optimal_prefixFree
    {input : List (α × Nat)} {tree : HuffmanTree α} {code : α → List Bool}
    (hsorted : input.Pairwise (fun a b => a.2 ≤ b.2)) (hne : input ≠ [])
    (hnd : (input.map Prod.fst).Nodup)
    (hresult : huffmanTwoQueue input = some tree)
    (hcode : MathlibExt.InformationTheory.IsPrefixFree
      fun symbol : {a // a ∈ input.map Prod.fst} => code symbol.1) :
    tree.weightedPathLength ≤ (input.map fun pair => pair.2 * (code pair.1).length).sum := by
  obtain ⟨tree', hresult', _, hopt, _⟩ := huffmanTwoQueue_correct hsorted hne
  rw [hresult] at hresult'
  cases hresult'
  obtain ⟨competitor, hadm, hcost⟩ :=
    HuffmanTree.exists_admissible_of_prefixFree hne hnd hcode
  exact (hopt competitor hadm).trans hcost

end HuffmanTwoQueue

end Cslib.Algorithms.Lean
