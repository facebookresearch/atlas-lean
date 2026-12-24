/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.SymmetryNodesIndex
import Mathlib.Tactic.NormNum

/-!
# Tests for the symmetry nodes index

* The index computed from its definition: $0$ for the cherry and for the fully balanced tree of
  height $3$, $2 = 4 - 2$ for the caterpillar with four leaves, and $2 = \mathrm{wt}(7) - 1$ for the
  weight tree for $7$ that joins the fully balanced trees of heights $2$, $1$ and $0$.
* From the extremal statement: the caterpillar with five leaves has index $3$; the weight tree
  above belongs to the weight trees for $7$ and has index $2$; the tree with six leaves whose root
  joins two caterpillars with three leaves is no weight tree for $6$.
* There are $3$ minimal trees with $7$ leaves and $1$ with $6$ leaves; a tree with $8$ leaves is
  minimal exactly when it is the fully balanced tree of height $3$, which is also exactly when its
  index is $0$.
* The input of a program computing the index: for every drawing with $n$ leaves and vertices
  numbered in preorder from $o$, there are $2n - 2$ edges and the edge of index $e$ enters the
  vertex numbered $o + 1 + e$; the one-leaf drawing gives $1$ at word $0$ and $0$ at every other
  word, and its outputs are the memories with $0$ at word $0$; the cherry gives the words
  $2, 1, 2, 1, 3, 0$ at words $0, \dots, 5$; the two drawings of the tree with three leaves have
  the same shape and differ at word $3$; and the weight trees for $0$ form the empty set.
* No constant $C$ makes the program that halts at once meet the bound $C n$ with the index at
  word $0$ for every drawing; that program reads and writes no memory word, and no constants $C$
  and $D$ make it meet the time bound $C n$ with the index at word $0$ and the memory bound $D n$
  for every drawing.
-/

namespace DomainsTest.Biology.Phylogenetics.SymmetryNodesIndex

open Domains.Biology.Phylogenetics.SymmetryNodesIndex MathlibExt.Combinatorics
open MathlibExt.Biology.Phylogenetics.TreeCount Cslib.Computability
open scoped Nat

/-! ### The index from its definition -/

-- The cherry: its root is a symmetry node.
example : symmetryNodesIndex (Horton.fork Horton.leaf Horton.leaf) = 0 := by
  classical
  simp [symmetryNodesIndex, symmetryNodeCount_fork]

-- The fully balanced tree of height `3`: all seven internal vertices are symmetry nodes.
example : symmetryNodeCount (fullyBalanced 3) = 7 ∧ symmetryNodesIndex (fullyBalanced 3) = 0 := by
  classical
  simp [symmetryNodesIndex, fullyBalanced, symmetryNodeCount_fork]

-- The caterpillar with four leaves: only the parent of its cherry is a symmetry node.
example : symmetryNodesIndex ((Horton.fork Horton.leaf)^[3] Horton.leaf) = 2 := by
  classical
  have h₃ : Horton.leaf ≠ Horton.fork Horton.leaf (Horton.fork Horton.leaf Horton.leaf) :=
    ne_of_apply_ne Horton.leafCount (by simp)
  have h₂ : Horton.leaf ≠ Horton.fork Horton.leaf Horton.leaf :=
    ne_of_apply_ne Horton.leafCount (by simp)
  rw [show (Horton.fork Horton.leaf)^[3] Horton.leaf = Horton.fork Horton.leaf
    (Horton.fork Horton.leaf (Horton.fork Horton.leaf Horton.leaf)) from rfl]
  simp [symmetryNodesIndex, symmetryNodeCount_fork, h₃, h₂]

-- The weight tree for `7 = 2² + 2¹ + 2⁰` whose top tree is a caterpillar: its two non-symmetry
-- nodes are the internal vertices of the top tree.
private def weight7 : Horton.Shape :=
  Horton.fork (fullyBalanced 2) (Horton.fork (fullyBalanced 1) (fullyBalanced 0))

example : symmetryNodesIndex weight7 = 2 := by
  classical
  have h₁ : fullyBalanced 1 ≠ fullyBalanced 0 := ne_of_apply_ne Horton.leafCount (by simp)
  have h₂ : fullyBalanced 2 ≠ Horton.fork (fullyBalanced 1) (fullyBalanced 0) :=
    ne_of_apply_ne Horton.leafCount (by simp)
  rw [symmetryNodesIndex, weight7, symmetryNodeCount_fork, symmetryNodeCount_fork]
  simp only [h₁, h₂, ↓reduceIte]
  simp [fullyBalanced, symmetryNodeCount_fork]

/-! ### The extremal statement -/

-- The caterpillar with five leaves has the greatest index `5 - 2` among the trees with five
-- leaves.
example : symmetryNodesIndex ((Horton.fork Horton.leaf)^[4] Horton.leaf) = 3 :=
  ((symmetryNodesIndex_extremal.2.2.1 5 (by norm_num)).2 _ rfl).mpr rfl

-- The weight tree for `7` is a weight tree for `7`, with the least index `wt(7) - 1 = 2`.
example : weight7 ∈ weightTrees 7 ∧ symmetryNodesIndex weight7 = 2 := by
  have hmem : weight7 ∈ weightTrees 7 :=
    ⟨.node (.leaf 2) (.node (.leaf 1) (.leaf 0)), by decide, rfl⟩
  have hcount : Horton.leafCount weight7 = 7 := by simp [weight7]
  refine ⟨hmem, ?_⟩
  have := ((symmetryNodesIndex_extremal.2.2.2.1 7 (by norm_num)).2 _ hcount).mpr hmem
  rw [this]
  norm_num

-- Two caterpillars with three leaves below a symmetric root: index `2`, which is not the least
-- index `wt(6) - 1 = 1` on six leaves, so this tree is no weight tree.
example : Horton.fork ((Horton.fork Horton.leaf)^[2] Horton.leaf)
    ((Horton.fork Horton.leaf)^[2] Horton.leaf) ∉ weightTrees 6 := by
  have hcount : Horton.leafCount (Horton.fork ((Horton.fork Horton.leaf)^[2] Horton.leaf)
      ((Horton.fork Horton.leaf)^[2] Horton.leaf)) = 6 := rfl
  have hcat : symmetryNodesIndex ((Horton.fork Horton.leaf)^[2] Horton.leaf) = 1 :=
    ((symmetryNodesIndex_extremal.2.2.1 3 (by norm_num)).2 _ rfl).mpr rfl
  have hsni : symmetryNodesIndex (Horton.fork ((Horton.fork Horton.leaf)^[2] Horton.leaf)
      ((Horton.fork Horton.leaf)^[2] Horton.leaf)) = 2 := by
    rw [symmetryNodesIndex_extremal.1 _ _ rfl, hcat]
  intro h
  have := ((symmetryNodesIndex_extremal.2.2.2.1 6 (by norm_num)).2 _ hcount).mpr h
  rw [hsni] at this
  norm_num at this

-- Three minimal trees with seven leaves: the three top trees on the blocks of sizes 4, 2 and 1.
example : Nat.card {T : Horton.Shape // Horton.leafCount T = 7 ∧
    ∀ T' : Horton.Shape, Horton.leafCount T' = 7 →
      symmetryNodesIndex T ≤ symmetryNodesIndex T'} = 3 := by
  rw [(symmetryNodesIndex_extremal.2.2.2.2.1 7 (by norm_num))]
  norm_num [Nat.doubleFactorial]

-- One minimal tree with six leaves, since `6 = 2² + 2¹` has binary weight two.
example : Nat.card {T : Horton.Shape // Horton.leafCount T = 6 ∧
    ∀ T' : Horton.Shape, Horton.leafCount T' = 6 →
      symmetryNodesIndex T ≤ symmetryNodesIndex T'} = 1 := by
  rw [(symmetryNodesIndex_extremal.2.2.2.2.1 6 (by norm_num))]
  norm_num [Nat.doubleFactorial]

-- On eight leaves the fully balanced tree of height `3` is the only minimal tree, and it is the
-- only tree of index `0`.
example (T : Horton.Shape) (hT : Horton.leafCount T = 8) :
    ((∀ T' : Horton.Shape, Horton.leafCount T' = 8 →
      symmetryNodesIndex T ≤ symmetryNodesIndex T') ↔ T = fullyBalanced 3) ∧
    (symmetryNodesIndex T = 0 ↔ T = fullyBalanced 3) := by
  refine ⟨symmetryNodesIndex_extremal.2.2.2.2.2.2 3 T hT, ?_⟩
  rw [symmetryNodesIndex_extremal.2.2.2.2.2.1]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [hT] at hk
    have : k = 3 := Nat.pow_right_injective (le_refl 2) (by simpa using hk.symm)
    rw [this]
  · rintro rfl
    exact ⟨3, by simp, rfl⟩

/-! ### The input of a program computing the index -/

-- A drawing with `n` leaves has `2 n - 2` edges.
example (t : PlaneTree Unit) (o : ℕ) :
    (Cost.preorderEdges t o).length = 2 * t.leaves.card - 2 := by
  induction t generalizing o with
  | leaf a => rfl
  | node l r hl hr =>
    have := Multiset.card_pos.mpr (PlaneTree.leaves_ne_zero l)
    have := Multiset.card_pos.mpr (PlaneTree.leaves_ne_zero r)
    simp only [Cost.preorderEdges, List.length_append, List.length_cons, hl, hr, PlaneTree.leaves,
      Multiset.card_add]
    omega

-- The edge of index `e` enters the vertex numbered `o + 1 + e`.
example (t : PlaneTree Unit) (o e : ℕ) (h : e < (Cost.preorderEdges t o).length) :
    ((Cost.preorderEdges t o)[e]).2 = o + 1 + e := by
  have hlen : ∀ (s : PlaneTree Unit) (p : ℕ),
      (Cost.preorderEdges s p).length = 2 * s.leaves.card - 2 := by
    intro s
    induction s with
    | leaf a => intro p; rfl
    | node l' r' hl' hr' =>
      intro p
      have := Multiset.card_pos.mpr (PlaneTree.leaves_ne_zero l')
      have := Multiset.card_pos.mpr (PlaneTree.leaves_ne_zero r')
      simp only [Cost.preorderEdges, List.length_append, List.length_cons, hl', hr',
        PlaneTree.leaves, Multiset.card_add]
      omega
  induction t generalizing o e with
  | leaf a => simp [Cost.preorderEdges] at h
  | node l r hl hr =>
    have hm := Multiset.card_pos.mpr (PlaneTree.leaves_ne_zero l)
    have hl2 := hlen l (o + 1)
    simp only [Cost.preorderEdges, List.cons_append] at h ⊢
    rcases e with _ | e
    · simp
    · simp only [List.getElem_cons_succ]
      rw [List.getElem_append]
      split_ifs with he
      · rw [hl (o + 1) e he]
        omega
      · rcases Nat.lt_or_ge (e - (Cost.preorderEdges l (o + 1)).length) 1 with h0 | h1
        · have h00 : e - (Cost.preorderEdges l (o + 1)).length = 0 := by omega
          simp only [h00, List.getElem_cons_zero]
          omega
        · obtain ⟨k, hk⟩ : ∃ k, e - (Cost.preorderEdges l (o + 1)).length = k + 1 :=
            ⟨e - (Cost.preorderEdges l (o + 1)).length - 1, by omega⟩
          simp only [hk, List.getElem_cons_succ]
          rw [hr]
          omega

-- The one-leaf drawing: the leaf count `1`, then zeros; an output holds the index `0`.
example (w : ℕ) : Cost.input (.leaf ()) 0 = 1 ∧ Cost.input (.leaf ()) (w + 1) = 0 := by
  simp [Cost.input, Cost.preorderEdges, PlaneTree.leaves]

example (mem : ℕ → ℝ) : Cost.Outputs (.leaf ()) mem ↔ mem 0 = 0 := by
  have h : symmetryNodesIndex (Horton.shape (.leaf ())) = 0 :=
    (symmetryNodesIndex_extremal.2.2.2.2.2.1 _).mpr ⟨0, rfl, rfl⟩
  rw [Cost.Outputs, h, Nat.cast_zero]

-- No tree has no leaf, so there is no weight tree for `0`.
example : weightTrees 0 = ∅ := by
  ext T
  simp only [weightTrees, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro top h
  exact absurd (by simpa using h) (PlaneTree.leaves_ne_zero top)

-- The cherry: two leaves, the edges `(1, 2)` and `(1, 3)`, then zeros.
example : (List.range 6).map (Cost.input (.node (.leaf ()) (.leaf ()))) = [2, 1, 2, 1, 3, 0] := by
  simp [Cost.input, Cost.preorderEdges, PlaneTree.leaves, List.range_succ]

-- The two drawings of the tree with three leaves: word `3` holds the upper end of the edge into
-- vertex `3`, which is vertex `2` in one drawing and the root in the other.
example : Cost.input (.node (.node (.leaf ()) (.leaf ())) (.leaf ())) 3 = 2 ∧
    Cost.input (.node (.leaf ()) (.node (.leaf ()) (.leaf ()))) 3 = 1 ∧
    Horton.shape (.node (.node (.leaf ()) (.leaf ())) (.leaf ())) =
      Horton.shape (.node (.leaf ()) (.node (.leaf ()) (.leaf ()))) := by
  refine ⟨?_, ?_, Quot.sound (.root _ _)⟩ <;>
    simp [Cost.input, Cost.preorderEdges, PlaneTree.leaves]

-- The program that halts at once leaves the input in memory, so it meets no linear bound.
private theorem halt_not_linear_time : ¬ ∃ C : ℕ, ∀ (n : ℕ) (t : PlaneTree Unit),
    t.leaves.card = n → ∃ mem,
      RealExpRAM.run [.halt] (C * n) 0 (Cost.input t) = some mem ∧ Cost.Outputs t mem := by
  rintro ⟨C, hC⟩
  obtain ⟨mem, hrun, hout⟩ := hC 2 (.node (.leaf ()) (.leaf ())) rfl
  have h0 : symmetryNodesIndex (Horton.shape (.node (.leaf ()) (.leaf ()))) = 0 :=
    (symmetryNodesIndex_extremal.2.2.2.2.2.1 _).mpr ⟨1, rfl, rfl⟩
  rcases C with _ | C
  · simp [RealExpRAM.run] at hrun
  · rw [show (C + 1) * 2 = (2 * C + 1) + 1 by ring] at hrun
    simp only [RealExpRAM.run, List.getElem?_cons_zero, Option.some.injEq] at hrun
    subst hrun
    rw [Cost.Outputs, h0] at hout
    simp [Cost.input, PlaneTree.leaves] at hout

-- The program that halts at once reads and writes no memory word.
example (fuel : ℕ) (t : PlaneTree Unit) :
    RealExpRAM.usedWords [.halt] fuel 0 (Cost.input t) = ∅ := by
  cases fuel <;> simp [RealExpRAM.usedWords]

-- It meets no linear time and memory bounds together.
example : ¬ ∃ C D : ℕ, ∀ (n : ℕ) (t : PlaneTree Unit), t.leaves.card = n →
    (∃ mem, RealExpRAM.run [.halt] (C * n) 0 (Cost.input t) = some mem ∧ Cost.Outputs t mem) ∧
    (RealExpRAM.usedWords [.halt] (C * n) 0 (Cost.input t)).card ≤ D * n := by
  rintro ⟨C, D, h⟩
  exact halt_not_linear_time ⟨C, fun n t ht => (h n t ht).1⟩

end DomainsTest.Biology.Phylogenetics.SymmetryNodesIndex
