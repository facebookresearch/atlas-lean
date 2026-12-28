/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinaryHeap.OperationCost
public import CSLibExt.Algorithms.Lean.Greedy.Huffman
import Mathlib.Tactic.Ring

/-!
# Heap-event costs of Huffman's algorithm

The definitions in this file instrument the heap operations that the existing Huffman
construction actually performs. Discarding the counter recovers, in turn, `huffmanHeapOfForest`,
`extractTwoMin?`, `huffmanLoop`, and `huffman`. Failure paths retain the heap costs incurred
before the failure: a loop iteration whose table lookup fails is still charged for its two
extractions.

A cost pair counts heap value comparisons and actual heap swaps, including a
root-replacement swap whenever extraction has at least two entries to work with. The bounds are
therefore explicit heap-event bounds, not bounds on every comparison in the program or on physical
running time. The model excludes:

* input validation, including the emptiness test and the symbol comparisons in the duplicate
  check;
* construction of the initial forest and table, table lookups, serial equality tests, table
  updates and appends, and the final scan that checks whether the table still holds a work item;
* weight arithmetic and tree construction;
* index arithmetic, bounds checks, reads, calls, and the implementation of one lexicographic
  priority comparison; and
* allocation, copying, and reference counting for arrays, tables, and trees, including copying
  that may underlie a heap append, pop, or swap.

Within that model, the initial pushes and the merge loop together use an explicit
$O(n \log n)$ number of heap events for an input with $n$ entries. The loop uses `TimeM.bind`
explicitly where a heap result in `Type` is sequenced with a tree result in an arbitrary universe;
ordinary monad notation would fix both results to one universe.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean

universe u

/-- **Extracting two minima shrinks a Huffman heap by two entries.** If extracting two minima
from a binary min-heap $h$ of Huffman priorities succeeds with remaining heap $r$, then
$|r| + 2 = |h|$, where the bars denote the sizes of the level-order arrays. -/
theorem extractTwoMin_rest_data_size {heap : MinHeap HuffmanPriority}
    {choice : HuffmanTwoMin} (h : extractTwoMin? heap = some choice) :
    choice.rest.data.size + 2 = heap.data.size := by
  cases hfirst : heap.extractMin with
  | none => simp [extractTwoMin?, hfirst] at h
  | some firstResult =>
      rcases firstResult with ⟨first, afterFirst⟩
      cases hsecond : afterFirst.extractMin with
      | none => simp [extractTwoMin?, hfirst, hsecond] at h
      | some secondResult =>
          rcases secondResult with ⟨second, rest⟩
          have hchoice : HuffmanTwoMin.mk first second rest = choice :=
            Option.some.inj (by simpa [extractTwoMin?, hfirst, hsecond] using h)
          subst choice
          have hone := heap.extractMin_data_size hfirst
          have htwo := afterFirst.extractMin_data_size hsecond
          dsimp only
          omega

private theorem initialHuffmanForestFrom_length {α : Type u}
    (serial : Nat) (input : List (α × Nat)) :
    (initialHuffmanForestFrom serial input).length = input.length := by
  induction input generalizing serial with
  | nil => rfl
  | cons item input ih =>
      rcases item with ⟨symbol, weight⟩
      simp [initialHuffmanForestFrom, ih]

/-- **The initial Huffman forest has one item per input entry.** For every list of weighted
symbols, the initial forest and the input have the same length. -/
theorem initialHuffmanForest_length {α : Type u} (input : List (α × Nat)) :
    (initialHuffmanForest input).length = input.length :=
  initialHuffmanForestFrom_length 0 input

namespace TimeM

/-- **Pushing a Huffman forest onto a heap, with heap-event counts.** Starting from a binary
min-heap of Huffman priorities, insert the priorities of a list of work items one at a time, in
list order, using timed heap insertion. The cost is the componentwise sum of the costs of those
insertions; reading each priority from its work item is free in this model. -/
def huffmanHeapOfForestFrom {α : Type u} (heap : MinHeap HuffmanPriority) :
    List (HuffmanWorkItem α) → TimeM (Nat × Nat) (MinHeap HuffmanPriority)
  | [] => pure heap
  | item :: forest => do
      let next ← heapPush heap item.priority
      huffmanHeapOfForestFrom next forest

/-- **Discarding the counter recovers a fold of canonical pushes.** Timed insertion of a forest's
priorities onto a heap returns exactly the heap obtained by folding canonical insertion over the
forest, in list order, starting from that heap. -/
theorem ret_huffmanHeapOfForestFrom {α : Type u} (heap : MinHeap HuffmanPriority)
    (forest : List (HuffmanWorkItem α)) :
    (huffmanHeapOfForestFrom heap forest).ret =
      forest.foldl (fun heap item => heap.push item.priority) heap := by
  induction forest generalizing heap with
  | nil => rfl
  | cons item forest ih =>
      simp only [huffmanHeapOfForestFrom, ret_bind, ret_heapPush, ih, List.foldl_cons]

/-- **Size after pushing a Huffman forest.** If a heap has $n$ entries and a forest has $k$ work
items, the heap returned by timed insertion of the forest's priorities has $n + k$ entries. -/
theorem huffmanHeapOfForestFrom_data_size {α : Type u} (heap : MinHeap HuffmanPriority)
    (forest : List (HuffmanWorkItem α)) :
    (huffmanHeapOfForestFrom heap forest).ret.data.size =
      heap.data.size + forest.length := by
  induction forest generalizing heap with
  | nil => simp [huffmanHeapOfForestFrom]
  | cons item forest ih =>
      have hsize : (heapPush heap item.priority).ret.data.size = heap.data.size + 1 := by
        rw [ret_heapPush]
        exact heap.push_data_size item.priority
      simp only [huffmanHeapOfForestFrom, ret_bind, ih, hsize, List.length_cons]
      omega

/-- **Heap-event bound for pushing a Huffman forest.** If a heap has $n$ entries, a forest has
$k$ work items, and timed insertion of the forest's priorities counts $c$ heap value comparisons
and $s$ heap swaps, then $c + s \le k \cdot 2 \lfloor \log_2 (n + k) \rfloor$. Each push starts
with at most $n + k - 1$ entries when $k$ is positive, which gives the logarithmic factor. -/
theorem events_huffmanHeapOfForestFrom_le {α : Type u} (heap : MinHeap HuffmanPriority)
    (forest : List (HuffmanWorkItem α)) :
    (huffmanHeapOfForestFrom heap forest).time.1 +
        (huffmanHeapOfForestFrom heap forest).time.2 ≤
      forest.length * (2 * Nat.log2 (heap.data.size + forest.length)) := by
  induction forest generalizing heap with
  | nil => simp [huffmanHeapOfForestFrom]
  | cons item forest ih =>
      have hpush := events_heapPush_le heap item.priority
      have hlog := log2_mono
        (show heap.data.size + 1 ≤ heap.data.size + (forest.length + 1) by omega)
      have hsize : (heapPush heap item.priority).ret.data.size = heap.data.size + 1 := by
        rw [ret_heapPush]
        exact heap.push_data_size item.priority
      have hrec := ih (heapPush heap item.priority).ret
      rw [hsize, show heap.data.size + 1 + forest.length =
        heap.data.size + (forest.length + 1) by omega] at hrec
      have hsucc : (forest.length + 1) *
            (2 * Nat.log2 (heap.data.size + (forest.length + 1))) =
          forest.length * (2 * Nat.log2 (heap.data.size + (forest.length + 1))) +
            2 * Nat.log2 (heap.data.size + (forest.length + 1)) := by ring
      simp only [huffmanHeapOfForestFrom, time_bind, Prod.fst_add, Prod.snd_add,
        List.length_cons]
      omega

/-- **Timed heap of a Huffman work forest.** The timed heap of a forest is obtained from the empty
binary min-heap by timed insertion of the work items' priorities, one at a time and in list
order, exactly as the canonical construction inserts them. -/
def huffmanHeapOfForest {α : Type u} (forest : List (HuffmanWorkItem α)) :
    TimeM (Nat × Nat) (MinHeap HuffmanPriority) :=
  huffmanHeapOfForestFrom MinHeap.empty forest

/-- **Discarding the counter recovers the canonical initial heap.** For every Huffman work
forest, the timed heap construction returns exactly `huffmanHeapOfForest` for that forest,
including its level-order array. -/
theorem ret_huffmanHeapOfForest {α : Type u} (forest : List (HuffmanWorkItem α)) :
    (huffmanHeapOfForest forest).ret = Cslib.Algorithms.Lean.huffmanHeapOfForest forest := by
  unfold huffmanHeapOfForest Cslib.Algorithms.Lean.huffmanHeapOfForest
  exact ret_huffmanHeapOfForestFrom _ _

/-- **The timed initial heap has one priority per work item.** For a forest with $k$ work items,
the heap produced by the timed initial pushes has $k$ entries. -/
theorem huffmanHeapOfForest_data_size {α : Type u} (forest : List (HuffmanWorkItem α)) :
    (huffmanHeapOfForest forest).ret.data.size = forest.length := by
  have h := huffmanHeapOfForestFrom_data_size MinHeap.empty forest
  simpa [huffmanHeapOfForest, MinHeap.empty] using h

/-- **Heap-event bound for the initial Huffman pushes.** For a forest with $k$ work items, the
heap value comparisons and heap swaps in the initial pushes number at most
$k \cdot 2 \lfloor \log_2 k \rfloor$ together. Forest and table construction aren't counted. -/
theorem events_huffmanHeapOfForest_le {α : Type u} (forest : List (HuffmanWorkItem α)) :
    (huffmanHeapOfForest forest).time.1 + (huffmanHeapOfForest forest).time.2 ≤
      forest.length * (2 * Nat.log2 forest.length) := by
  have h := events_huffmanHeapOfForestFrom_le MinHeap.empty forest
  simpa [huffmanHeapOfForest, MinHeap.empty] using h

/-- **Extracting two Huffman minima, with heap-event counts.** Extract the minimum of a heap of
Huffman priorities with timed extraction and, when that succeeds, extract the minimum of the
remaining heap in the same way. The result records both priorities and the heap left after them;
it is absent when either extraction meets an empty heap. A failed second extraction doesn't erase
the cost of the first. -/
def huffmanExtractTwoMin? (heap : MinHeap HuffmanPriority) :
    TimeM (Nat × Nat) (Option HuffmanTwoMin) := do
  let firstResult ← heapExtractMin heap
  match firstResult with
  | none => pure none
  | some (first, afterFirst) => do
      let secondResult ← heapExtractMin afterFirst
      match secondResult with
      | none => pure none
      | some (second, rest) => pure (some ⟨first, second, rest⟩)

/-- **Discarding the counter recovers canonical two-minimum extraction.** For every heap of
Huffman priorities, timed two-minimum extraction returns exactly `extractTwoMin?` for that heap,
including the remaining heap's level-order array when it succeeds. -/
theorem ret_huffmanExtractTwoMin? (heap : MinHeap HuffmanPriority) :
    (huffmanExtractTwoMin? heap).ret = extractTwoMin? heap := by
  cases hfirst : heap.extractMin with
  | none => simp [huffmanExtractTwoMin?, extractTwoMin?, ret_heapExtractMin, hfirst]
  | some firstResult =>
      rcases firstResult with ⟨first, afterFirst⟩
      cases hsecond : afterFirst.extractMin <;>
        simp [huffmanExtractTwoMin?, extractTwoMin?, ret_heapExtractMin, hfirst, hsecond]

/-- **Heap-event bound for extracting two Huffman minima.** If a heap of Huffman priorities has
$n$ entries, timed two-minimum extraction uses at most $6 \lfloor \log_2 n \rfloor + 2$ heap
value comparisons and swaps together. The constant allows one root-replacement swap in each
extraction, although an empty or singleton extraction doesn't perform one. -/
theorem events_huffmanExtractTwoMin_le (heap : MinHeap HuffmanPriority) :
    (huffmanExtractTwoMin? heap).time.1 + (huffmanExtractTwoMin? heap).time.2 ≤
      6 * Nat.log2 heap.data.size + 2 := by
  have hfirstCost := events_heapExtractMin_le_log2_size heap
  cases hfirst : (heapExtractMin heap).ret with
  | none =>
      simp [huffmanExtractTwoMin?, hfirst]
      omega
  | some firstResult =>
      rcases firstResult with ⟨first, afterFirst⟩
      have hcanon : heap.extractMin = some (first, afterFirst) := by
        rw [← ret_heapExtractMin, hfirst]
      have hsize := heap.extractMin_data_size hcanon
      have hsecondCost := events_heapExtractMin_le_log2_size afterFirst
      have hlog := log2_mono (show afterFirst.data.size ≤ heap.data.size by omega)
      cases hsecond : (heapExtractMin afterFirst).ret <;>
        simp [huffmanExtractTwoMin?, hfirst, hsecond] <;> omega

/-- **The bounded Huffman merge loop, with heap-event counts.** This loop mirrors `huffmanLoop`
step for step. With fuel $0$ it performs the final timed extraction and then the canonical table
lookup and emptiness checks. With fuel $n + 1$ it performs timed two-minimum extraction, the two
canonical table removals, timed insertion of the merged priority, and the recursive timed loop;
if extraction or either table removal fails, it fails with the heap cost incurred so far.

Only the heap extractions and insertions contribute to the counter. Table work, including the
final table scan, weight arithmetic, tree construction, and allocation or copying are excluded. -/
def huffmanLoop {α : Type u} :
    Nat → Nat → MinHeap HuffmanPriority → Array (Option (HuffmanWorkItem α)) →
      TimeM (Nat × Nat) (Option (HuffmanTree α))
  | 0, _, heap, table =>
      TimeM.bind (heapExtractMin heap) fun result =>
      pure (match result with
        | none => none
        | some (priority, restHeap) =>
            match takeSerial? priority.serial table with
            | some (tree, remaining) =>
                if restHeap.data.isEmpty && (huffmanTableForest remaining).isEmpty then
                  some tree
                else
                  none
            | _ => none)
  | fuel + 1, nextSerial, heap, table =>
      TimeM.bind (huffmanExtractTwoMin? heap) fun result =>
      match result with
      | none => pure none
      | some choice =>
          match takeSerial? choice.first.serial table with
          | none => pure none
          | some (firstTree, afterFirst) =>
              match takeSerial? choice.second.serial afterFirst with
              | none => pure none
              | some (secondTree, remaining) =>
                  let priority := ⟨choice.first.weight + choice.second.weight, nextSerial⟩
                  let tree := HuffmanTree.fork firstTree secondTree
                  TimeM.bind (heapPush choice.rest priority) fun nextHeap =>
                    huffmanLoop fuel (nextSerial + 1) nextHeap
                      (remaining.push (some ⟨priority, tree⟩))

/-- **Discarding the counter recovers the canonical Huffman loop.** For every fuel, next serial,
heap, and table, the timed loop and `huffmanLoop` fail together or return the same tree. -/
theorem ret_huffmanLoop {α : Type u} (fuel nextSerial : Nat)
    (heap : MinHeap HuffmanPriority) (table : Array (Option (HuffmanWorkItem α))) :
    (huffmanLoop fuel nextSerial heap table).ret =
      Cslib.Algorithms.Lean.huffmanLoop fuel nextSerial heap table := by
  induction fuel generalizing nextSerial heap table with
  | zero =>
      simp only [huffmanLoop, TimeM.bind, Cslib.Algorithms.Lean.huffmanLoop,
        ret_heapExtractMin, ret_pure]
      rfl
  | succ fuel ih =>
      cases hchoice : extractTwoMin? heap with
      | none =>
          simp [huffmanLoop, TimeM.bind, Cslib.Algorithms.Lean.huffmanLoop,
            ret_huffmanExtractTwoMin?, hchoice]
      | some choice =>
          cases hfirst : takeSerial? choice.first.serial table with
          | none =>
              simp [huffmanLoop, TimeM.bind, Cslib.Algorithms.Lean.huffmanLoop,
                ret_huffmanExtractTwoMin?, hchoice, hfirst]
          | some firstResult =>
              rcases firstResult with ⟨firstTree, afterFirst⟩
              cases hsecond : takeSerial? choice.second.serial afterFirst with
              | none =>
                  simp [huffmanLoop, TimeM.bind, Cslib.Algorithms.Lean.huffmanLoop,
                    ret_huffmanExtractTwoMin?, hchoice, hfirst, hsecond]
              | some secondResult =>
                  rcases secondResult with ⟨secondTree, remaining⟩
                  simp [huffmanLoop, TimeM.bind, Cslib.Algorithms.Lean.huffmanLoop,
                    ret_huffmanExtractTwoMin?, hchoice, hfirst, hsecond, ret_heapPush, ih]

/-- **Heap-event bound for the Huffman merge loop.** Let the timed loop have fuel $k$ and start
with a heap of $n$ priorities; the next serial and table are arbitrary. Its heap value comparisons
and heap swaps number at most
$k(8 \lfloor \log_2 n \rfloor + 2) + (3 \lfloor \log_2 n \rfloor + 1)$ together.

The first term allows two extractions and one insertion for each merge, including possible
root-replacement swaps, and the second allows the final extraction. The bound also covers failure
paths, because a successful merge leaves one fewer heap entry and a failed step doesn't recurse.
Table work, weight arithmetic, tree construction, and allocation or copying aren't counted. -/
theorem events_huffmanLoop_le {α : Type u} (fuel nextSerial : Nat)
    (heap : MinHeap HuffmanPriority) (table : Array (Option (HuffmanWorkItem α))) :
    (huffmanLoop fuel nextSerial heap table).time.1 +
        (huffmanLoop fuel nextSerial heap table).time.2 ≤
      fuel * (8 * Nat.log2 heap.data.size + 2) + (3 * Nat.log2 heap.data.size + 1) := by
  induction fuel generalizing nextSerial heap table with
  | zero =>
      have h := events_heapExtractMin_le_log2_size heap
      simp [huffmanLoop, TimeM.bind]
      omega
  | succ fuel ih =>
      have htwo := events_huffmanExtractTwoMin_le heap
      have hsucc : (fuel + 1) * (8 * Nat.log2 heap.data.size + 2) =
          fuel * (8 * Nat.log2 heap.data.size + 2) + (8 * Nat.log2 heap.data.size + 2) := by
        ring
      cases hchoice : (huffmanExtractTwoMin? heap).ret with
      | none =>
          simp [huffmanLoop, TimeM.bind, hchoice]
          omega
      | some choice =>
          have hcanon : extractTwoMin? heap = some choice := by
            rw [← ret_huffmanExtractTwoMin?, hchoice]
          have hsize := extractTwoMin_rest_data_size hcanon
          cases hfirst : takeSerial? choice.first.serial table with
          | none =>
              simp [huffmanLoop, TimeM.bind, hchoice, hfirst]
              omega
          | some firstResult =>
              rcases firstResult with ⟨firstTree, afterFirst⟩
              cases hsecond : takeSerial? choice.second.serial afterFirst with
              | none =>
                  simp [huffmanLoop, TimeM.bind, hchoice, hfirst, hsecond]
                  omega
              | some secondResult =>
                  rcases secondResult with ⟨secondTree, remaining⟩
                  let priority : HuffmanPriority :=
                    ⟨choice.first.weight + choice.second.weight, nextSerial⟩
                  have hpush := events_heapPush_le choice.rest priority
                  have hlog := log2_mono
                    (show choice.rest.data.size + 1 ≤ heap.data.size by omega)
                  have hnextSize : (heapPush choice.rest priority).ret.data.size =
                      choice.rest.data.size + 1 := by
                    rw [ret_heapPush]
                    exact choice.rest.push_data_size priority
                  have hrec := ih (nextSerial + 1) (heapPush choice.rest priority).ret
                    (remaining.push
                      (some ⟨priority, HuffmanTree.fork firstTree secondTree⟩))
                  rw [hnextSize] at hrec
                  have hmul : fuel * (8 * Nat.log2 (choice.rest.data.size + 1) + 2) ≤
                      fuel * (8 * Nat.log2 heap.data.size + 2) :=
                    Nat.mul_le_mul le_rfl (by omega)
                  dsimp only [priority] at hpush hrec
                  simp [huffmanLoop, TimeM.bind, hchoice, hfirst, hsecond]
                  omega

/-- **Huffman's algorithm, with heap-event counts.** This construction performs the canonical
input validation first, without charging for it. When validation succeeds, it makes the timed
initial pushes in input order and then runs the timed merge loop with the canonical fuel, next
serial, and initial table. Validation failure therefore has heap cost $(0, 0)$, but that cost
says nothing about the duplicate check that preceded it.

The counter includes heap value comparisons and heap swaps only. Validation, forest and table
construction, all table work, weight arithmetic, tree construction, and allocation or copying are
excluded. -/
def huffman {α : Type u} [DecidableEq α]
    (input : List (α × Nat)) : TimeM (Nat × Nat) (Option (HuffmanTree α)) :=
  if input.isEmpty || !(input.map Prod.fst).Nodup then
    pure none
  else
    let forest := initialHuffmanForest input
    TimeM.bind (huffmanHeapOfForest forest) fun heap =>
      huffmanLoop (input.length - 1) input.length heap (initialHuffmanTable input)

/-- **Discarding the counter recovers canonical Huffman coding.** For every list of weighted
symbols, timed and canonical Huffman construction fail together or return the same tree. -/
theorem ret_huffman {α : Type u} [DecidableEq α] (input : List (α × Nat)) :
    (huffman input).ret = Cslib.Algorithms.Lean.huffman input := by
  unfold huffman Cslib.Algorithms.Lean.huffman
  split
  · rfl
  · simp [TimeM.bind, ret_huffmanHeapOfForest, ret_huffmanLoop]

/-- **Heap-event bound for Huffman's algorithm.** For an input with $n$ entries, the heap value
comparisons and heap swaps in the initial pushes and merge loop number at most
$(n + 1)(10 \lfloor \log_2 n \rfloor + 2)$ together. This is an explicit $O(n \log n)$
heap-event bound, including root-replacement swaps in extraction.

It isn't a running-time bound for the whole construction. Input validation and its symbol
comparisons, forest and table construction, table lookups and updates, the final table scan,
weight arithmetic, tree construction, and allocation or copying are all outside the model. -/
theorem events_huffman_le {α : Type u} [DecidableEq α] (input : List (α × Nat)) :
    (huffman input).time.1 + (huffman input).time.2 ≤
      (input.length + 1) * (10 * Nat.log2 input.length + 2) := by
  unfold huffman
  split
  · simp
  · have hinitial := events_huffmanHeapOfForest_le (initialHuffmanForest input)
    rw [initialHuffmanForest_length] at hinitial
    have hloop := events_huffmanLoop_le (input.length - 1) input.length
      (huffmanHeapOfForest (initialHuffmanForest input)).ret (initialHuffmanTable input)
    have hsize := huffmanHeapOfForest_data_size (initialHuffmanForest input)
    rw [initialHuffmanForest_length] at hsize
    rw [hsize] at hloop
    have hmul : (input.length - 1) * (8 * Nat.log2 input.length + 2) ≤
        input.length * (8 * Nat.log2 input.length + 2) :=
      Nat.mul_le_mul (Nat.sub_le _ _) le_rfl
    have hring : (input.length + 1) * (10 * Nat.log2 input.length + 2) =
        input.length * (2 * Nat.log2 input.length) +
          input.length * (8 * Nat.log2 input.length + 2) +
          (10 * Nat.log2 input.length + 2) := by ring
    simp only [TimeM.bind, Prod.fst_add, Prod.snd_add]
    omega

end TimeM

end Cslib.Algorithms.Lean
