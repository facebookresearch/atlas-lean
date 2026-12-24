/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.AvlTree.Complexity
public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import MathlibExt.Algorithms.DominatedIntervalFilter

/-!
# Counting the plane sweep for alignment filtering

`DominatedIntervalFilter.sweepCost` charges a fixed logarithmic amount for each tree operation
and does not count sorting. Here `filterT` starts with the unsorted segments. It sorts **events**,
not just coordinates, so it never scans the input to discover what changes at a coordinate.
The active AVL tree carries `DominatedIntervalFilter.key`; a second AVL tree holds the marked
indices. Both updates and searches use the trees themselves, not enumerations of their keys.

The operation count includes event creation and dispatch, merge-sort comparisons, AVL costs
as in `AvlTree.Complexity`, navigation and walk tests. Indexing the input and comparing scores,
coordinates or indices take constant time. Pattern matching, projections, recursion itself and
keeping the trace are free. The output is the tree of marks; enumerations used to specify sets
of keys are not part of the computation. This is a comparison and tree-operation model, not a
bit complexity bound or a timing of Lean evaluation.

## References

The algorithm follows the ATLAS page *Plane-sweep filtering of dominated alignment segments*,
Algorithm and statement 2, which credits [C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and
S. Aluru, *A fast adaptive algorithm for computing whole-genome homology maps* (Bioinformatics,
2018, §2.2)][jain2018homology] (not read; unverified). The choice of merge sort, AVL trees
and the accounting conventions are specific to this model.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry.AlignmentFilterTime

open MathlibExt.Algorithms.DominatedIntervalFilter

variable {α : Type*} {n : ℕ}

/-- An event ordered by coordinate, then kind (end before start), then segment index. -/
abbrev Event (n : ℕ) := ℤ ×ₗ (Bool ×ₗ Fin n)

/-- Form and merge-sort the two events per segment, charging one unit per event created and
one per comparison. Equal coordinates retain all their events, even for identical segments. -/
def sortedEvents (S : Fin n → Segment α) : TimeM ℕ (List (Event n)) := do
  let events : List (Event n) := (List.finRange n).flatMap fun i =>
    [toLex ((S i).start, toLex (true, i)), toLex ((S i).stop + 1, toLex (false, i))]
  TimeM.tick (2 * n)
  TimeM.mergeSort events

/-- On an ordered tree, find the greatest key strictly below `bound`, or the maximum if
`bound` is absent. `best` is the fallback when no such key exists in this subtree. Charge
one per nonempty node and one per comparison with a present bound. -/
def maxBelowT {β : Type*} [LinearOrder β] (bound : Option β) :
    AvlTree.Tree β → Option β → TimeM ℕ (Option β)
  | .empty, best => pure best
  | .node _ l k r, best => do
    TimeM.tick 1
    match bound with
    | none => maxBelowT bound r (some k)
    | some b =>
      TimeM.tick 1
      if k < b then maxBelowT bound r (some k) else maxBelowT bound l best

/-- The active tree uses the sweep's lexicographic score, start and index keys. -/
abbrev Key (α : Type*) (n : ℕ) := α ×ₗ (ℤ ×ₗ Fin n)

variable [LinearOrder α]

/-- With `fuel` searches left, take the maximum (no previous key) or the predecessor of the
last key. Stop on exhaustion, a score change or an old mark. Each search incurs one walk step
in addition to its navigation cost; comparing two scores costs one. Mark lookups and insertions
are counted AVL operations. Return the updated tree of marked indices. -/
def walkT (t : AvlTree.Tree (Key α n)) :
    ℕ → Option (Key α n) → AvlTree.Tree (Fin n) → TimeM ℕ (AvlTree.Tree (Fin n))
  | 0, _, marks => pure marks
  | fuel + 1, prev, marks => do
    let search := maxBelowT prev t none
    TimeM.tick (1 + search.time)
    let some k := search.ret | return marks
    if let some p := prev then
      TimeM.tick 1
      if (ofLex k).1 ≠ (ofLex p).1 then return marks
    let i := (ofLex (ofLex k).2).2
    if ← AvlTree.containsT i marks then return marks
    let marks' ← AvlTree.insertT i marks
    walkT t fuel (some k) marks'

/-- One update's cost and the marks before and after its timed walk. A skipped walk returns
its input at zero cost. The two trees let us specify new marks without computing a difference
inside the sweep. -/
structure Step (n : ℕ) where
  updateTime : ℕ
  oldMarks : AvlTree.Tree (Fin n)
  walk : TimeM ℕ (AvlTree.Tree (Fin n))

/-- Process the sorted event stream from given active and marked trees. Charge one dispatch
per event, the active-tree update and the walk, returning the final marks and the trace in
event order. Walk only at the end of a nonfinal coordinate's events, when the active tree is
nonempty, with room for all `n` keys and a final unsuccessful predecessor search. -/
def runEvents (S : Fin n → Segment α) :
    List (Event n) → AvlTree.Tree (Key α n) → AvlTree.Tree (Fin n) →
    TimeM ℕ (AvlTree.Tree (Fin n) × List (Step n))
  | [], _, marks => pure (marks, [])
  | e :: es, t, marks => do
    let (x, tag) := ofLex e
    let (start, i) := ofLex tag
    let update := if start then AvlTree.insertT (key S i) t else AvlTree.deleteT (key S i) t
    let walk : TimeM ℕ (AvlTree.Tree (Fin n)) :=
      match es, update.ret with
      | f :: _, .node .. =>
        if x < (ofLex f).1 then walkT update.ret (n + 1) none marks else pure marks
      | _, _ => pure marks
    TimeM.tick (1 + update.time + walk.time)
    let (output, steps) ← runEvents S es update.ret walk.ret
    return (output, ⟨update.time, marks, walk⟩ :: steps)

/-- The timed alignment filter on unsorted weighted integer segments. Sort the events and
run the sweep with both trees initially empty, returning the mark tree and the event trace. -/
def filterT (S : Fin n → Segment α) : TimeM ℕ (AvlTree.Tree (Fin n) × List (Step n)) := do
  let events ← sortedEvents S
  runEvents S events .empty .empty

end Cslib.Algorithms.Lean.Geometry.AlignmentFilterTime
