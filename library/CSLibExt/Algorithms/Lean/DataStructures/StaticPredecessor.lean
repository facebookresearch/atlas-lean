/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree
public import CSLibExt.Algorithms.Lean.DataStructures.XFastTrie
public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Data.Finset.Card

/-!
# Static predecessor queries on word keys

Both predecessor and rank include the query key when it is stored. The query goal
specifies linear storage and a time budget indexed by cardinality and width. It makes
no claim that a particular bound is achieved.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.StaticPredecessor

open Cslib.Computability.Machines.WordRAM

variable {w : ℕ}

/-- Count the distinct `w`-bit keys in `K` at most `q`, including `q` itself.

Source: M. L. Fredman and D. E. Willard, "Surpassing the Information Theoretic Bound with
Fusion Trees", Journal of Computer and System Sciences 47(3), 1993 (not read; unverified).

Source: E. D. Demaine, "6.851: Advanced Data Structures", lecture notes on integer data
structures and fusion trees, Massachusetts Institute of Technology, 2012-2021
(not read; unverified). -/
def rank (K : Finset (Fin (2 ^ w))) (q : Fin (2 ^ w)) : ℕ :=
  (K.filter (· ≤ q)).card

/-- Return the greatest stored `w`-bit key at most `q`, or `none` if every key exceeds `q`.

Source: M. L. Fredman and D. E. Willard, "Surpassing the Information Theoretic Bound with
Fusion Trees", Journal of Computer and System Sciences 47(3), 1993 (not read; unverified).

Source: E. D. Demaine, "6.851: Advanced Data Structures", lecture notes on integer data
structures and fusion trees, Massachusetts Institute of Technology, 2012-2021
(not read; unverified). -/
def predecessor (K : Finset (Fin (2 ^ w))) (q : Fin (2 ^ w)) : Option (Fin (2 ^ w)) :=
  if h : (K.filter (· ≤ q)).Nonempty then some ((K.filter (· ≤ q)).max' h) else none

/-- A static layout, a word-RAM program and a convention for reading its output.
The encoding is independent of the query. At each key count and width a fixed status
code can signal a missing key. Otherwise the program must output the key itself. -/
structure Scheme where
  /-- The stored words for a set of distinct keys. -/
  encode : ∀ w, Finset (Fin (2 ^ w)) → List (Fin (2 ^ w))
  /-- A single finite program for all queries. -/
  program : List Instruction
  /-- Optional absence marker for register zero, depending only on key count and width. -/
  absent : ℕ → ∀ w, Option (BitVec w)

/-- A match with the absence marker for `n` keys gives `none`. In all other cases,
read the second output word directly as the answer. -/
def Scheme.decode (S : Scheme) (n : ℕ) (flag value : BitVec w) : Option (Fin (2 ^ w)) :=
  if S.absent n w = some flag then none else some value.toFin

/-- An exact `WordRAM.RunsIn` execution with `cells` memory words of width `w` and
`steps` successful instructions. Its input is the query followed by the static layout.
Reading registers zero and one at termination must give the inclusive predecessor. -/
def Scheme.Realizes (S : Scheme) (K : Finset (Fin (2 ^ w))) (q : Fin (2 ^ w))
    (cells steps : ℕ) : Prop :=
  ∃ (m : ℕ) (width space : ℕ → ℕ) (hw : width m = w)
      (input : Fin m → BitVec (width m)) (final : State (width m) (space m)),
    space m = cells ∧
    List.ofFn (fun i => ((input i).cast hw).toFin) = q :: S.encode w K ∧
    RunsIn S.program width space input steps final ∧
    S.decode K.card ((final.reg 0).cast hw) ((final.reg 1).cast hw) = predecessor K q

/-- The static predecessor goal on a word RAM. One constant bounds the number of
stored words per key. For `n` keys the machine has at most `c * max 1 n` data and work
cells plus a query cell, allowing constant workspace on empty inputs. At word width
`w`, every query must return the inclusive answer within `time n w` instructions.
The bound is uniform in the keys and query.

Source: M. L. Fredman and D. E. Willard, "Surpassing the Information Theoretic Bound with
Fusion Trees", Journal of Computer and System Sciences 47(3), 1993 (not read; unverified).

Source: E. D. Demaine, "6.851: Advanced Data Structures", lecture notes on integer data
structures and fusion trees, Massachusetts Institute of Technology, 2012-2021
(not read; unverified). -/
def Scheme.MeetsGoal (S : Scheme) (time : ℕ → ℕ → ℕ) : Prop :=
  ∃ c : ℕ, ∀ w (K : Finset (Fin (2 ^ w))),
    (S.encode w K).length ≤ c * K.card ∧
    ∀ q, ∃ cells ≤ c * max 1 K.card + 1, ∃ steps ≤ time K.card w, S.Realizes K q cells steps

/-- A successful query returns a stored key at most `q` dominating all other such
keys. This is `Finset.max'_eq_iff` on the nonempty filtered set. -/
theorem predecessor_eq_some_iff (K : Finset (Fin (2 ^ w))) (q x : Fin (2 ^ w)) :
    predecessor K q = some x ↔ x ∈ K ∧ x ≤ q ∧ ∀ y ∈ K, y ≤ q → y ≤ x := by
  unfold predecessor
  split
  · simp only [Option.some.injEq, Finset.max'_eq_iff, Finset.mem_filter, and_imp, and_assoc]
  · rename_i h
    exact iff_of_false (by simp) fun hx => h ⟨x, Finset.mem_filter.mpr ⟨hx.1, hx.2.1⟩⟩

/-- Absence means that every stored key strictly exceeds the query, including
the vacuous case of an empty set. This uses `Finset.filter_eq_empty_iff` for the
keys at most `q`. -/
theorem predecessor_eq_none_iff (K : Finset (Fin (2 ^ w))) (q : Fin (2 ^ w)) :
    predecessor K q = none ↔ ∀ x ∈ K, q < x := by
  have h : predecessor K q = none ↔ ¬ (K.filter (· ≤ q)).Nonempty := by
    unfold predecessor
    split <;> simp_all
  simp only [h, Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff, not_le]

/-- Rank vanishes exactly on unsuccessful queries, by `Finset.card_filter_eq_zero_iff`
and `predecessor_eq_none_iff`. -/
theorem rank_eq_zero_iff (K : Finset (Fin (2 ^ w))) (q : Fin (2 ^ w)) :
    rank K q = 0 ↔ predecessor K q = none := by
  simp only [rank, Finset.card_filter_eq_zero_iff, not_le, predecessor_eq_none_iff]

/-- On the contents of an x-fast trie, an exact hit returns the query. Otherwise the
inclusive answer agrees with the strict `XFastTrie.predecessor`. -/
theorem predecessor_contents (t : XFastTrie w) (q : Fin (2 ^ w)) :
    predecessor t.contents q = if q ∈ t.contents then some q else t.predecessor q := by
  split
  · rename_i h
    exact (predecessor_eq_some_iff _ _ _).mpr ⟨h, le_rfl, fun _ _ hle => hle⟩
  · rename_i h
    have he : t.contents.filter (· ≤ q) = t.contents.filter (· < q) :=
      Finset.filter_congr fun x hx => Ne.le_iff_lt (fun e => h (e ▸ hx))
    simp only [predecessor, XFastTrie.predecessor, he]

/-- For an ordered binary search tree, inclusive rank on its keys is the strict
`BinarySearchTree.rank` plus one exactly when the query occurs in the tree. -/
theorem rank_inorder (t : BinaryTree (Fin (2 ^ w))) (ht : BinarySearchTree.Ordered t)
    (q : Fin (2 ^ w)) :
    rank (BinarySearchTree.inorder t).toFinset q =
      BinarySearchTree.rank q t + if q ∈ (BinarySearchTree.inorder t).toFinset then 1 else 0 := by
  let K := (BinarySearchTree.inorder t).toFinset
  have hstrict : (K.filter (· < q)).card = BinarySearchTree.rank q t := by
    rw [List.Nodup.card_eq_countP (BinarySearchTree.inorder_nodup ht),
      List.countP_eq_length_filter, BinarySearchTree.rank_eq_count_inorder]
  rw [← hstrict, rank]
  by_cases h : q ∈ K
  · have he : K.filter (· ≤ q) = insert q (K.filter (· < q)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, le_iff_lt_or_eq]
      grind
    rw [he, Finset.card_insert_of_notMem (by simp), ite_eq_left h]
  · have he : K.filter (· ≤ q) = K.filter (· < q) :=
      Finset.filter_congr fun x hx => Ne.le_iff_lt (fun e => h (e ▸ hx))
    rw [he, ite_eq_right h, Nat.add_zero]

end Cslib.Algorithms.Lean.StaticPredecessor
