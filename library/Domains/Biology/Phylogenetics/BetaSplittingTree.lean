/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.CartesianTree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Tree.Basic
import Mathlib.Tactic.Linarith

/-!
# Ranked planar trees of the Beta-splitting evolutionary model

Sainudiin and Veber grow a ranked planar binary tree from two sequences of numbers $u_i$ and
$b_i$ in $[0, 1]$. Every leaf carries a subinterval of $[0, 1]$, and the root starts as a single
leaf carrying $[0, 1]$. At step $i$, the leaf whose interval $[c, d]$ contains $u_i$ becomes the
internal node with label $i$; its left new leaf carries $[c, c + (d - c) b_i]$ and its right new
leaf carries $[c + (d - c) b_i, d]$. This file defines this organizing map for arbitrary real
sequences (`organize`), the intervals of the leaves (`leafIntervals`), ranked planar binary trees
(`IsRanked`) and the numbers of internal nodes in the left and right subtrees of each internal
node (`subtreeSizes`). It proves that, when all the numbers lie in $[0, 1]$, a step splits the
leftmost leaf whose interval contains $u_i$ (`leafIntervals_splitLeafAt`), and that `k` steps give
a ranked tree with `k` internal nodes and `k + 1` leaves.

Trees are Mathlib's `BinaryTree ℕ`: `nil` is a leaf, and `node i l r` is an internal node with
label `i`, left subtree `l` and right subtree `r`. The intervals are not stored: the interval of
a node is determined by its path from the root, that is, by the labels on that path and its left
or right turns, and by the numbers $b_i$. Ranked trees are stated with CSLibExt's inorder traversal
(`Cslib.Algorithms.Lean.BinarySearchTree.inorder`) and min-heap order
(`Cslib.Algorithms.Lean.CartesianTree.HeapOrdered`).

## Main definitions

* `splitLeafAt`: one step of the organizing map.
* `leafIntervals`: the intervals of the leaves, from left to right.
* `organize`: the tree after `k` steps.
* `IsRanked`: ranked planar binary trees.
* `subtreeSizes`: the pairs $(n_i^L, n_i^R)$ of a tree.

## References

* [R. Sainudiin and A. Veber, *A Beta-splitting model for evolutionary trees*
  (§1, §2.2, §3.1)][sainudiin2016beta]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.BetaSplittingTree

/-- **One step of the organizing map.** Let $u$, $x$ and $y$ be real numbers and $b$ a real
sequence. Let the root of `t`, a planar binary tree whose internal nodes carry natural number
labels, carry the interval $[x, y]$, and let an internal node with label $j$ that carries $[c, d]$
give its left child $[c, m_j]$ and its right child $[m_j, d]$, where $m_j = c + (d - c)\, b_j$ is
its split point. Starting from the root, move to the left child of an internal node $j$ when
$u \le m_j$ and to its right child otherwise; the leaf reached becomes an internal node with label
$k$ whose two children are leaves.

Source: introduced here, for the organizing map of [R. Sainudiin and A. Veber, *A Beta-splitting
model for evolutionary trees* (§2.2, Step i)][sainudiin2016beta], which is defined there for
numbers $u_i, b_i$ in $[0, 1]$. -/
noncomputable def splitLeafAt (b : ℕ → ℝ) (u : ℝ) (k : ℕ) :
    BinaryTree ℕ → ℝ → ℝ → BinaryTree ℕ
  | .nil, _, _ => .node k .nil .nil
  | .node j l r, x, y =>
      if u ≤ x + (y - x) * b j then .node j (splitLeafAt b u k l x (x + (y - x) * b j)) r
      else .node j l (splitLeafAt b u k r (x + (y - x) * b j) y)

/-- **The intervals of the leaves.** Let $b$ be a real sequence, let the root of `t`, a planar
binary tree whose internal nodes carry natural number labels, carry the interval $[x, y]$, and let
an internal node with label $j$ that carries $[c, d]$ give its left child
$[c, c + (d - c)\, b_j]$ and its right child $[c + (d - c)\, b_j, d]$. These are the intervals
that the leaves of `t` carry, each given by the pair of its endpoints, listed from left to right.

Source: introduced here, for the intervals carried by the leaves in the organizing map of
[R. Sainudiin and A. Veber, *A Beta-splitting model for evolutionary trees*
(§2.2)][sainudiin2016beta], which is defined there for numbers $b_i$ in $[0, 1]$. -/
noncomputable def leafIntervals (b : ℕ → ℝ) : BinaryTree ℕ → ℝ → ℝ → List (ℝ × ℝ)
  | .nil, x, y => [(x, y)]
  | .node j l r, x, y =>
      leafIntervals b l x (x + (y - x) * b j) ++ leafIntervals b r (x + (y - x) * b j) y

/-- **The organizing map.** Let $u = (u_i)$ and $b = (b_i)$ be real sequences, with any real
values. This is the ranked planar binary tree built from them in $k$ steps. Start from a single
leaf, the root, carrying the interval $[0, 1]$; an internal node with label $j$ that carries
$[c, d]$ gives its left child $[c, c + (d - c)\, b_j]$ and its right child
$[c + (d - c)\, b_j, d]$. At step $i = 1, \dots, k$, the leaf reached from the root by moving to
the left child of an internal node exactly when $u_i$ is at most its split point
$c + (d - c)\, b_j$, and to its right child otherwise, becomes the internal node with label $i$,
whose two children are leaves. When every $u_i$ and every $b_j$ lies in $[0, 1]$, this is the
leftmost leaf whose interval contains $u_i$, so a tie, where $u_i$ is an endpoint of two
intervals, goes to the left. The terms $u_0$, $b_0$ and $u_1$ are not used: the first step always
splits the root.

Source: introduced here, for the organizing map of [R. Sainudiin and A. Veber, *A Beta-splitting
model for evolutionary trees* (§2.2)][sainudiin2016beta], which is defined there for numbers
$u_i, b_i$ in $[0, 1]$. -/
noncomputable def organize (u b : ℕ → ℝ) : ℕ → BinaryTree ℕ
  | 0 => .nil
  | k + 1 => splitLeafAt b (u (k + 1)) (k + 1) (organize u b k) 0 1

/-- **Ranked planar binary tree.** A planar binary tree with natural number labels on its $k$
internal nodes is ranked when its labels are $1, \dots, k$, each on exactly one internal node
(its inorder traversal is a permutation of $1, \dots, k$), and it is min-heap ordered: the label
of every internal node is at most every label in its two subtrees, hence smaller, since the labels
are distinct. The label of an internal node is its rank, the step at which it is split.

Source: [R. Sainudiin and A. Veber, *A Beta-splitting model for evolutionary trees*
(§1, p. 4, and §2.2)][sainudiin2016beta]. -/
def IsRanked (t : BinaryTree ℕ) : Prop :=
  (Cslib.Algorithms.Lean.BinarySearchTree.inorder t).Perm (List.range' 1 t.numNodes) ∧
    Cslib.Algorithms.Lean.CartesianTree.HeapOrdered t

/-- **Subtree sizes at the internal nodes.** For each internal node $i$ of a planar binary tree,
in preorder, the pair $(n_i^L, n_i^R)$ of the numbers of internal nodes in its left and in its
right subtree. A node whose two children are leaves gives $(0, 0)$.

Source: [R. Sainudiin and A. Veber, *A Beta-splitting model for evolutionary trees*
(§3.1)][sainudiin2016beta]. -/
def subtreeSizes {α : Type*} : BinaryTree α → List (ℕ × ℕ)
  | .nil => []
  | .node _ l r => (l.numNodes, r.numNodes) :: (subtreeSizes l ++ subtreeSizes r)

/-- **A step adds one internal node.** The tree `splitLeafAt b u k t x y` has one internal node
more than `t`.

Source: derived here. -/
theorem numNodes_splitLeafAt (b : ℕ → ℝ) (u : ℝ) (k : ℕ) (t : BinaryTree ℕ) (x y : ℝ) :
    (splitLeafAt b u k t x y).numNodes = t.numNodes + 1 := by
  induction t generalizing x y with
  | nil => simp [splitLeafAt]
  | node j l r hl hr =>
    unfold splitLeafAt
    split_ifs <;> simp only [BinaryTree.numNodes, hl, hr] <;> omega

/-- **A step adds its label.** The inorder traversal of `splitLeafAt b u k t x y` is, up to
order, the inorder traversal of `t` followed by `k`.

Source: derived here. -/
theorem inorder_splitLeafAt_perm (b : ℕ → ℝ) (u : ℝ) (k : ℕ) (t : BinaryTree ℕ) (x y : ℝ) :
    (Cslib.Algorithms.Lean.BinarySearchTree.inorder (splitLeafAt b u k t x y)).Perm
      (Cslib.Algorithms.Lean.BinarySearchTree.inorder t ++ [k]) := by
  induction t generalizing x y with
  | nil => simp [splitLeafAt]
  | node j l r hl hr =>
    unfold splitLeafAt
    split_ifs
    · simp only [Cslib.Algorithms.Lean.BinarySearchTree.inorder_node, List.append_assoc,
        List.cons_append]
      refine ((hl _ _).append_right _).trans ?_
      rw [List.append_assoc]
      exact List.Perm.append_left _ (List.perm_append_comm.trans (by simp))
    · simp only [Cslib.Algorithms.Lean.BinarySearchTree.inorder_node, List.append_assoc,
        List.cons_append]
      exact ((hr _ _).cons j).append_left _

/-- **A step keeps the tree min-heap ordered.** If `t` is min-heap ordered and all its labels
are at most `k`, then `splitLeafAt b u k t x y` is min-heap ordered.

Source: derived here. -/
theorem heapOrdered_splitLeafAt (b : ℕ → ℝ) (u : ℝ) {k : ℕ} {t : BinaryTree ℕ}
    (ht : Cslib.Algorithms.Lean.CartesianTree.HeapOrdered t) (hk : ∀ m ∈ t, m ≤ k) (x y : ℝ) :
    Cslib.Algorithms.Lean.CartesianTree.HeapOrdered (splitLeafAt b u k t x y) := by
  have mem_split : ∀ (s : BinaryTree ℕ) (x' y' : ℝ) (m : ℕ),
      m ∈ splitLeafAt b u k s x' y' → m ∈ s ∨ m = k := by
    intro s x' y' m hm
    have h := (inorder_splitLeafAt_perm b u k s x' y').mem_iff.1
      (Cslib.Algorithms.Lean.BinarySearchTree.mem_inorder.2 hm)
    simpa [Cslib.Algorithms.Lean.BinarySearchTree.mem_inorder] using h
  induction t generalizing x y with
  | nil =>
    simp [splitLeafAt, Cslib.Algorithms.Lean.CartesianTree.HeapOrdered,
      Cslib.Algorithms.Lean.BinarySearchTree.All]
  | node j l r hl hr =>
    obtain ⟨htl, htr, hjl, hjr⟩ := ht
    have hjk : j ≤ k := hk j (by simp)
    have hkl : ∀ m ∈ l, m ≤ k := fun m hm => hk m (by simp [hm])
    have hkr : ∀ m ∈ r, m ≤ k := fun m hm => hk m (by simp [hm])
    rw [Cslib.Algorithms.Lean.BinarySearchTree.all_iff_forall_mem] at hjl hjr
    unfold splitLeafAt
    split_ifs
    · refine ⟨hl htl hkl _ _, htr, ?_, ?_⟩
      · rw [Cslib.Algorithms.Lean.BinarySearchTree.all_iff_forall_mem]
        intro m hm
        rcases mem_split l _ _ m hm with hm | rfl
        · exact hjl m hm
        · exact hjk
      · rwa [Cslib.Algorithms.Lean.BinarySearchTree.all_iff_forall_mem]
    · refine ⟨htl, hr htr hkr _ _, ?_, ?_⟩
      · rwa [Cslib.Algorithms.Lean.BinarySearchTree.all_iff_forall_mem]
      · rw [Cslib.Algorithms.Lean.BinarySearchTree.all_iff_forall_mem]
        intro m hm
        rcases mem_split r _ _ m hm with hm | rfl
        · exact hjr m hm
        · exact hjk

/-- **Leaf intervals end no later than the root's interval.** If $x \le y$ and every $b_j$ lies in
$[0, 1]$, then every interval in `leafIntervals b t x y` ends at a point at most $y$.

Source: derived here. -/
theorem snd_le_of_mem_leafIntervals {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) :
    ∀ (t : BinaryTree ℕ) {x y : ℝ}, x ≤ y → ∀ p ∈ leafIntervals b t x y, p.2 ≤ y
  | .nil, x, y, _, p, hp => by
    rw [leafIntervals, List.mem_singleton] at hp
    simp [hp]
  | .node j l r, x, y, hxy, p, hp => by
    have h1 : 0 ≤ (y - x) * b j := mul_nonneg (sub_nonneg.2 hxy) (hb j).1
    have h2 : 0 ≤ (y - x) * (1 - b j) := mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 (hb j).2)
    rw [leafIntervals, List.mem_append] at hp
    rcases hp with hp | hp
    · exact (snd_le_of_mem_leafIntervals hb l (by linarith) p hp).trans (by linarith)
    · exact snd_le_of_mem_leafIntervals hb r (by linarith) p hp

/-- **A step splits the leftmost leaf whose interval contains `u`.** Let every $b_j$ lie in
$[0, 1]$, let the root of `t` carry $[x, y]$, and let $x \le u \le y$. Then the intervals of the
leaves of `t`, from left to right, are those of a list $P$, then an interval $[c, d]$ with
$c \le u \le d$, then those of a list $Q$, where every interval of $P$ ends before $u$. The
intervals of the leaves of `splitLeafAt b u k t x y` are those of $P$, then
$[c, c + (d - c)\, b_k]$ and $[c + (d - c)\, b_k, d]$, then those of $Q$. So the step splits the
leftmost leaf whose interval contains $u$, at $c + (d - c)\, b_k$.

Source: derived here. -/
theorem leafIntervals_splitLeafAt {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) (u : ℝ) (k : ℕ)
    (t : BinaryTree ℕ) {x y : ℝ} (hxu : x ≤ u) (huy : u ≤ y) :
    ∃ pre post : List (ℝ × ℝ), ∃ c d : ℝ,
      leafIntervals b t x y = pre ++ (c, d) :: post ∧
      leafIntervals b (splitLeafAt b u k t x y) x y =
        pre ++ (c, c + (d - c) * b k) :: (c + (d - c) * b k, d) :: post ∧
      c ≤ u ∧ u ≤ d ∧ ∀ p ∈ pre, p.2 < u := by
  induction t generalizing x y with
  | nil =>
    refine ⟨[], [], x, y, rfl, ?_, hxu, huy, by simp⟩
    simp [splitLeafAt, leafIntervals]
  | node j l r hl hr =>
    have hxy : x ≤ y := hxu.trans huy
    have h1 : 0 ≤ (y - x) * b j := mul_nonneg (sub_nonneg.2 hxy) (hb j).1
    by_cases hum : u ≤ x + (y - x) * b j
    · obtain ⟨pre, post, c, d, h₁, h₂, hcu, hud, hpre⟩ := hl hxu hum
      refine ⟨pre, post ++ leafIntervals b r (x + (y - x) * b j) y, c, d, ?_, ?_, hcu, hud,
        hpre⟩
      · simp [leafIntervals, h₁]
      · simp [splitLeafAt, hum, leafIntervals, h₂]
    · have hmu : x + (y - x) * b j < u := not_le.mp hum
      obtain ⟨pre, post, c, d, h₁, h₂, hcu, hud, hpre⟩ := hr hmu.le huy
      refine ⟨leafIntervals b l x (x + (y - x) * b j) ++ pre, post, c, d, ?_, ?_, hcu, hud, ?_⟩
      · simp [leafIntervals, h₁]
      · simp [splitLeafAt, hum, leafIntervals, h₂]
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact (snd_le_of_mem_leafIntervals hb l (by linarith) p hp).trans_lt hmu
        · exact hpre p hp

/-- **The organizing map counts its steps.** After `k` steps the tree has `k` internal nodes.

Source: derived here. -/
theorem numNodes_organize (u b : ℕ → ℝ) : ∀ k, (organize u b k).numNodes = k
  | 0 => rfl
  | k + 1 => (numNodes_splitLeafAt _ _ _ _ _ _).trans (congrArg (· + 1) (numNodes_organize u b k))

/-- **Leaves of the organizing map.** After `k` steps the tree has `k + 1` leaves.

Source: derived here. -/
theorem numLeaves_organize (u b : ℕ → ℝ) (k : ℕ) : (organize u b k).numLeaves = k + 1 := by
  rw [BinaryTree.numLeaves_eq_numNodes_succ, numNodes_organize]

/-- **The organizing map builds ranked trees.** For all sequences `u` and `b` and every `k`, the
tree `organize u b k` is a ranked planar binary tree.

Source: derived here. -/
theorem isRanked_organize (u b : ℕ → ℝ) (k : ℕ) : IsRanked (organize u b k) := by
  induction k with
  | zero => simp [IsRanked, organize, Cslib.Algorithms.Lean.CartesianTree.HeapOrdered]
  | succ k ih =>
    obtain ⟨hperm, hheap⟩ := ih
    rw [numNodes_organize] at hperm
    refine ⟨?_, ?_⟩
    · rw [numNodes_organize, organize, List.range'_concat]
      refine (inorder_splitLeafAt_perm _ _ _ _ _ _).trans ?_
      rw [Nat.one_mul, Nat.add_comm 1 k]
      exact hperm.append_right _
    · refine heapOrdered_splitLeafAt _ _ hheap (fun m hm => ?_) _ _
      have := List.mem_range'_1.1
        (hperm.subset (Cslib.Algorithms.Lean.BinarySearchTree.mem_inorder.2 hm))
      omega

/-- **Subtree sizes list the internal nodes.** A tree has one pair in `subtreeSizes` for each of
its internal nodes.

Source: derived here. -/
theorem length_subtreeSizes {α : Type*} :
    ∀ t : BinaryTree α, (subtreeSizes t).length = t.numNodes
  | .nil => rfl
  | .node _ l r => by
    rw [subtreeSizes, List.length_cons, List.length_append, length_subtreeSizes l,
      length_subtreeSizes r, BinaryTree.numNodes]

/-- **Subtree sizes ignore the labels.** Relabelling the internal nodes of a tree by any function
does not change its subtree sizes.

Source: derived here. -/
theorem subtreeSizes_map {α β : Type*} (f : α → β) (t : BinaryTree α) :
    subtreeSizes (t.map f) = subtreeSizes t := by
  induction t with
  | nil => rfl
  | node a l r hl hr =>
    have hnl : (l.map f).numNodes = l.numNodes := by
      rw [← length_subtreeSizes, hl, length_subtreeSizes]
    have hnr : (r.map f).numNodes = r.numNodes := by
      rw [← length_subtreeSizes, hr, length_subtreeSizes]
    simp only [BinaryTree.map, subtreeSizes, hl, hr, hnl, hnr]

end Domains.Biology.Phylogenetics.BetaSplittingTree
