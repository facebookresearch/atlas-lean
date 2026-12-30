/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Iterate
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Perm.Basic

/-!
# Local states on marked edges

The labels stay fixed during a move, but their order changes. A valid local cut rotates the
three outgoing successors and exchanges the two intervening blocks in the order list.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph.MarkedEdges

/-- Three mark labels in current physical order. -/
abbrev Cut := ℕ × ℕ × ℕ
/-- The physical order and the successor table on a finite set of marks. -/
structure State where
  /-- Labels in current black-edge order. -/
  order : List ℕ
  /-- Outgoing successor of each label, indexed by its original label. -/
  succ : List ℕ

-- A cut names three labels, in their current order, not three static ranks.
/-- Make the labeled cut when its three positions are legal. -/
def applyCut (s : State) (cut : Cut) : Option State :=
  let (a, b, c) := cut
  let i := s.order.idxOf a
  let j := s.order.idxOf b
  let k := s.order.idxOf c
  if i < j && j < k && k < s.order.length then
    let order := s.order.take i ++ (s.order.drop j).take (k - j) ++
      (s.order.drop i).take (j - i) ++ s.order.drop k
    let succ := (List.range s.succ.length).map fun v =>
      s.succ.getD (if v = a then c else if v = b then a else if v = c then b else v) 0
    some ⟨order, succ⟩
  else none

/-- Distinct labels reached in at most one traversal of the marked set. -/
def orbitList (s : State) (a : ℕ) : List ℕ := (List.iterate (s.succ.getD · 0) a s.succ.length).dedup

/-- The finite set underlying the bounded orbit list. -/
def orbit (s : State) (a : ℕ) : Finset ℕ := (orbitList s a).toFinset

/-- Count odd cycles at their least marked labels. -/
def countOdd (s : State) : ℕ := ((List.range s.succ.length).filter fun a =>
  (orbitList s a).all (a ≤ ·) && (orbitList s a).length % 2 = 1).length

/-- Check that three labeled cuts are legal and gain four odd cycles in total. -/
def checkState (s : State) (a b c : Cut) : Bool := Id.run do
  let some s' := applyCut s a | return false
  let some s'' := applyCut s' b | return false
  let some t := applyCut s'' c | return false
  return countOdd t == countOdd s + 4

end WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph.MarkedEdges
