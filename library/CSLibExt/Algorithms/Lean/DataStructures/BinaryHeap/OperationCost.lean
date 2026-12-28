/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinaryHeap.Cost
public import CSLibExt.Algorithms.Lean.DataStructures.BinaryHeap.SiftDownCost

/-!
# Binary-heap operation event costs

The timed operations in this file refine the canonical `MinHeap.push` and
`MinHeap.extractMin`: discarding a counter gives exactly the canonical result, including the
level-order array rather than only its multiset of elements. A cost `(c, s)` counts value
comparisons first and actual `Array.swap` calls second.

Pushing appends the new value and then counts every comparison and swap in the existing timed
sift-up. Extraction from an empty or singleton heap counts nothing, matching the canonical code,
which doesn't replace the root of a singleton. Extraction from a heap with at least two entries
counts one swap for `moveLastToRoot`, whose swap of the root with the last entry is followed by a
pop, and then counts every child-selection comparison, parent-child comparison, and swap in the
existing timed sift-down.

These are heap-event counts, not physical running-time bounds. Index arithmetic, bounds checks,
reads, pattern matching, recursive calls, and the implementation of one value comparison are
free in the model. Array append and pop, copying or allocation underlying an append, pop, or swap,
reference counting, and proof fields are also excluded. In particular, persistent-array copying
can cost more than the one event charged for a swap.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean

universe u

/-- **The binary logarithm is monotone.** For natural numbers $m \le n$, with the convention
that the logarithm of $0$ is $0$,
$\lfloor \log_2 m \rfloor \le \lfloor \log_2 n \rfloor$. -/
theorem log2_mono {m n : Nat} (h : m ≤ n) : Nat.log2 m ≤ Nat.log2 n := by
  cases m with
  | zero => simp
  | succ m =>
      have hn : n ≠ 0 := by omega
      exact (Nat.le_log2 hn).mpr ((Nat.log2_self_le (by simp)).trans h)

/-- **Insertion grows a binary min-heap by one entry.** For a binary min-heap $h$ over a
linearly ordered type and a value $x$, the level-order array of the heap obtained by inserting
$x$ into $h$ has one more entry than the level-order array of $h$. -/
theorem MinHeap.push_data_size {α : Type u} [LinearOrder α] (h : MinHeap α) (x : α) :
    (h.push x).data.size = h.data.size + 1 := by
  change (siftUp (h.data.push x) h.data.size).size = h.data.size + 1
  rw [(siftUp_perm (h.data.push x) h.data.size).size_eq]
  simp

/-- **Extraction shrinks a binary min-heap by one entry.** If extracting the minimum of a
binary min-heap $h$ returns a value $x$ and a remaining heap $r$, then the level-order array of
$r$ has one fewer entry than the level-order array of $h$, expressed here as
$|r| + 1 = |h|$ to avoid truncated subtraction. -/
theorem MinHeap.extractMin_data_size {α : Type u} [LinearOrder α]
    {h : MinHeap α} {x : α} {rest : MinHeap α}
    (hx : h.extractMin = some (x, rest)) : rest.data.size + 1 = h.data.size := by
  have hc := congrArg Multiset.card (h.extractMin_cons_elements hx)
  simpa [MinHeap.elements] using hc

namespace TimeM

/-- **Binary-heap insertion with comparison and swap counts.** To insert a value $x$ into a
binary min-heap $h$, append $x$ to the level-order array of $h$ and run timed sift-up from the old
length of that array. The returned heap contains the array produced by that timed sift-up, while
the cost pair counts its value comparisons and its actual swaps.

The append itself isn't a comparison or a swap, so it adds nothing to either coordinate. Its
allocation or copying is outside this heap-event model. -/
def heapPush {α : Type u} [LinearOrder α] (h : MinHeap α) (x : α) :
    TimeM (Nat × Nat) (MinHeap α) :=
  let run := siftUp (h.data.push x) h.data.size
  ⟨⟨run.ret, by
      rw [show run.ret = Cslib.Algorithms.Lean.siftUp (h.data.push x) h.data.size from
        ret_siftUp _ _]
      exact siftUp_ordered _ _ (push_siftUpReady h.data h.ordered x)⟩, run.time⟩

/-- **Discarding the counter recovers canonical insertion.** For every binary min-heap $h$ and
value $x$, timed insertion of $x$ into $h$ returns exactly the heap returned by canonical
insertion, with the same level-order array. -/
theorem ret_heapPush {α : Type u} [LinearOrder α] (h : MinHeap α) (x : α) :
    (heapPush h x).ret = h.push x := by
  unfold heapPush MinHeap.push
  dsimp only
  congr 1
  exact ret_siftUp _ _

/-- **The cost of timed insertion is the cost of its sift-up.** For a binary min-heap $h$ whose
level-order array has length $n$ and a value $x$, timed insertion of $x$ has exactly the
comparison and swap counts of timed sift-up from index $n$ in the array obtained by appending $x$
to the array of $h$. -/
theorem time_heapPush {α : Type u} [LinearOrder α] (h : MinHeap α) (x : α) :
    (heapPush h x).time = (siftUp (h.data.push x) h.data.size).time := rfl

/-- **Comparison bound for binary-heap insertion.** If a binary min-heap $h$ has $n$ entries,
timed insertion into $h$ makes at most $\lfloor \log_2 (n + 1) \rfloor$ value comparisons. -/
theorem comparisons_heapPush_le {α : Type u} [LinearOrder α] (h : MinHeap α) (x : α) :
    (heapPush h x).time.1 ≤ Nat.log2 (h.data.size + 1) := by
  rw [time_heapPush]
  exact comparisons_siftUp_le_log2 _ _

/-- **Swap bound for binary-heap insertion.** If a binary min-heap $h$ has $n$ entries, timed
insertion into $h$ makes at most $\lfloor \log_2 (n + 1) \rfloor$ swaps. -/
theorem swaps_heapPush_le {α : Type u} [LinearOrder α] (h : MinHeap α) (x : α) :
    (heapPush h x).time.2 ≤ Nat.log2 (h.data.size + 1) := by
  rw [time_heapPush]
  exact swaps_siftUp_le_log2 _ _

/-- **Combined event bound for binary-heap insertion.** If a binary min-heap $h$ has $n$
entries and timed insertion into $h$ counts $c$ value comparisons and $s$ swaps, then
$c + s \le 2 \lfloor \log_2 (n + 1) \rfloor$. -/
theorem events_heapPush_le {α : Type u} [LinearOrder α] (h : MinHeap α) (x : α) :
    (heapPush h x).time.1 + (heapPush h x).time.2 ≤
      2 * Nat.log2 (h.data.size + 1) := by
  have hc := comparisons_heapPush_le h x
  have hs := swaps_heapPush_le h x
  omega

/-- **Removing a nonempty heap's root, with comparison and swap counts.** If the level-order
array of a nonempty binary min-heap $h$ has one entry, the result is the empty heap at cost
$(0, 0)$, exactly as in the canonical operation, which performs no root replacement in this
case. If the array has at least two entries, the operation counts one swap for swapping the root
with the last entry before popping that entry, and then runs timed sift-down from the root of the
shortened array. The returned heap contains the array produced by that timed sift-down.

The pop and any allocation or copying underlying the swap and pop are outside this heap-event
model, although the swap itself is counted. -/
def heapExtractTail {α : Type u} [LinearOrder α]
    (h : MinHeap α) (hne : 0 < h.data.size) : TimeM (Nat × Nat) (MinHeap α) :=
  if hone : h.data.size = 1 then
    pure MinHeap.empty
  else
    have htwo : 1 < h.data.size := by omega
    let moved := moveLastToRoot h.data hne
    let run := siftDown moved 0
    ⟨⟨run.ret, by
        rw [show run.ret = Cslib.Algorithms.Lean.siftDown moved 0 from ret_siftDown _ _]
        exact siftDown_ordered moved 0
          (moveLastToRoot_siftDownReady h.data h.ordered htwo)⟩, (0, 1) + run.time⟩

/-- **Discarding the counter recovers canonical root removal.** For every nonempty binary
min-heap $h$, timed root removal returns exactly the heap returned by canonical root removal,
with the same level-order array. -/
theorem ret_heapExtractTail {α : Type u} [LinearOrder α]
    (h : MinHeap α) (hne : 0 < h.data.size) :
    (heapExtractTail h hne).ret = h.extractTail hne := by
  unfold heapExtractTail MinHeap.extractTail
  split
  · rfl
  · dsimp only
    congr 1
    exact ret_siftDown _ _

/-- **Root removal from a singleton costs nothing.** If a binary min-heap has one entry, timed
root removal has cost $(0, 0)$, because the canonical operation returns the empty heap without
swapping the root with a last entry. -/
theorem time_heapExtractTail_of_size_eq_one {α : Type u} [LinearOrder α]
    (h : MinHeap α) (hne : 0 < h.data.size) (hone : h.data.size = 1) :
    (heapExtractTail h hne).time = (0, 0) := by
  unfold heapExtractTail
  rw [dite_eq_left hone]
  rfl

/-- **Root replacement is charged before sift-down.** If a binary min-heap $h$ has at least two
entries, the cost of timed root removal is $(0, 1)$, for the swap that exchanges the root with
the last entry before the pop, plus componentwise the comparison and swap counts of timed
sift-down from the root of the shortened array. -/
theorem time_heapExtractTail_of_one_lt {α : Type u} [LinearOrder α]
    (h : MinHeap α) (hne : 0 < h.data.size) (htwo : 1 < h.data.size) :
    (heapExtractTail h hne).time =
      (0, 1) + (siftDown (moveLastToRoot h.data hne) 0).time := by
  unfold heapExtractTail
  rw [dite_eq_right (by omega)]

/-- **Extracting a binary heap's minimum, with comparison and swap counts.** Extraction from an
empty heap returns no result at cost $(0, 0)$. Extraction from a nonempty heap returns its root
entry together with the heap produced by timed root removal, and carries exactly that operation's
cost. Thus a singleton costs nothing, while a heap with at least two entries is charged for the
root-replacement swap and for every comparison and swap in the following sift-down. -/
def heapExtractMin {α : Type u} [LinearOrder α] (h : MinHeap α) :
    TimeM (Nat × Nat) (Option (α × MinHeap α)) :=
  if hne : 0 < h.data.size then do
    let rest ← heapExtractTail h hne
    pure (some (h.data[0]'hne, rest))
  else
    pure none

/-- **Discarding the counter recovers canonical extraction.** For every binary min-heap $h$,
timed extraction returns exactly the canonical extraction result: no result for an empty heap,
and otherwise the same root entry and the same remaining heap, including its level-order array. -/
theorem ret_heapExtractMin {α : Type u} [LinearOrder α] (h : MinHeap α) :
    (heapExtractMin h).ret = h.extractMin := by
  unfold heapExtractMin MinHeap.extractMin
  split
  · simp only [ret_bind, ret_pure, ret_heapExtractTail]
  · rfl

/-- **Extraction from an empty binary heap costs nothing.** If a binary min-heap has no entries,
timed extraction has cost $(0, 0)$: it makes no value comparisons and no swaps. -/
theorem time_heapExtractMin_of_size_eq_zero {α : Type u} [LinearOrder α]
    (h : MinHeap α) (hempty : h.data.size = 0) :
    (heapExtractMin h).time = (0, 0) := by
  unfold heapExtractMin
  rw [dite_eq_right (by omega)]
  rfl

/-- **Extraction from a singleton binary heap costs nothing.** If a binary min-heap has one
entry, timed extraction has cost $(0, 0)$, because canonical extraction returns that entry and
the empty heap without a root-replacement swap. -/
theorem time_heapExtractMin_of_size_eq_one {α : Type u} [LinearOrder α]
    (h : MinHeap α) (hone : h.data.size = 1) :
    (heapExtractMin h).time = (0, 0) := by
  unfold heapExtractMin
  rw [dite_eq_left (by omega : 0 < h.data.size)]
  simp only [time_bind, time_pure, time_heapExtractTail_of_size_eq_one h _ hone, add_zero]

/-- **The cost of nonempty extraction is the cost of root removal.** For a nonempty binary
min-heap $h$, timed extraction and timed root removal have the same comparison and swap counts;
returning the root entry adds no heap event. -/
theorem time_heapExtractMin_of_pos {α : Type u} [LinearOrder α]
    (h : MinHeap α) (hne : 0 < h.data.size) :
    (heapExtractMin h).time = (heapExtractTail h hne).time := by
  unfold heapExtractMin
  rw [dite_eq_left hne]
  simp

/-- **Comparison bound for root removal.** If a nonempty binary min-heap $h$ has $n$ entries,
timed root removal makes at most $2 \lfloor \log_2 (n - 1) \rfloor$ value comparisons. The
root-replacement swap makes no comparison, and the following sift-down works on an array with
$n - 1$ entries. -/
theorem comparisons_heapExtractTail_le {α : Type u} [LinearOrder α]
    (h : MinHeap α) (hne : 0 < h.data.size) :
    (heapExtractTail h hne).time.1 ≤ 2 * Nat.log2 (h.data.size - 1) := by
  by_cases hone : h.data.size = 1
  · rw [time_heapExtractTail_of_size_eq_one h hne hone]
    simp
  · have htwo : 1 < h.data.size := by omega
    have hsize : (moveLastToRoot h.data hne).size = h.data.size - 1 := by
      simp [moveLastToRoot]
    have hc := siftDown_comparisons_le (moveLastToRoot h.data hne) 0
    rw [hsize] at hc
    simp only [Nat.zero_add, show Nat.log2 1 = 0 from rfl, Nat.sub_zero] at hc
    rw [time_heapExtractTail_of_one_lt h hne htwo]
    simpa using hc

/-- **Swap bound for root removal.** If a nonempty binary min-heap $h$ has $n$ entries, timed
root removal makes at most $\lfloor \log_2 (n - 1) \rfloor + 1$ swaps. The final $1$ allows for
the root-replacement swap when $n \ge 2$; a singleton actually makes no swap. -/
theorem swaps_heapExtractTail_le {α : Type u} [LinearOrder α]
    (h : MinHeap α) (hne : 0 < h.data.size) :
    (heapExtractTail h hne).time.2 ≤ Nat.log2 (h.data.size - 1) + 1 := by
  by_cases hone : h.data.size = 1
  · rw [time_heapExtractTail_of_size_eq_one h hne hone]
    simp
  · have htwo : 1 < h.data.size := by omega
    have hsize : (moveLastToRoot h.data hne).size = h.data.size - 1 := by
      simp [moveLastToRoot]
    have hs := siftDown_swaps_le (moveLastToRoot h.data hne) 0
    rw [hsize] at hs
    simp only [Nat.zero_add, show Nat.log2 1 = 0 from rfl, Nat.sub_zero] at hs
    rw [time_heapExtractTail_of_one_lt h hne htwo]
    simp only [Prod.snd_add]
    omega

/-- **Comparison bound for binary-heap extraction.** If a binary min-heap $h$ has $n$ entries,
timed extraction makes at most $2 \lfloor \log_2 (n - 1) \rfloor$ value comparisons, with
truncated subtraction in $n - 1$; the empty and singleton cases make none. -/
theorem comparisons_heapExtractMin_le {α : Type u} [LinearOrder α] (h : MinHeap α) :
    (heapExtractMin h).time.1 ≤ 2 * Nat.log2 (h.data.size - 1) := by
  by_cases hne : 0 < h.data.size
  · rw [time_heapExtractMin_of_pos h hne]
    exact comparisons_heapExtractTail_le h hne
  · rw [time_heapExtractMin_of_size_eq_zero h (by omega)]
    simp

/-- **Swap bound for binary-heap extraction.** If a binary min-heap $h$ has $n$ entries, timed
extraction makes at most $\lfloor \log_2 (n - 1) \rfloor + 1$ swaps, with truncated subtraction
in $n - 1$. The final $1$ covers the root-replacement swap when $n \ge 2$. -/
theorem swaps_heapExtractMin_le {α : Type u} [LinearOrder α] (h : MinHeap α) :
    (heapExtractMin h).time.2 ≤ Nat.log2 (h.data.size - 1) + 1 := by
  by_cases hne : 0 < h.data.size
  · rw [time_heapExtractMin_of_pos h hne]
    exact swaps_heapExtractTail_le h hne
  · rw [time_heapExtractMin_of_size_eq_zero h (by omega)]
    simp

/-- **Combined event bound for binary-heap extraction.** If a binary min-heap $h$ has $n$
entries and timed extraction counts $c$ value comparisons and $s$ swaps, then
$c + s \le 3 \lfloor \log_2 (n - 1) \rfloor + 1$, with truncated subtraction in $n - 1$. -/
theorem events_heapExtractMin_le {α : Type u} [LinearOrder α] (h : MinHeap α) :
    (heapExtractMin h).time.1 + (heapExtractMin h).time.2 ≤
      3 * Nat.log2 (h.data.size - 1) + 1 := by
  have hc := comparisons_heapExtractMin_le h
  have hs := swaps_heapExtractMin_le h
  omega

/-- **A size-only event bound for binary-heap extraction.** If a binary min-heap $h$ has $n$
entries and timed extraction counts $c$ value comparisons and $s$ swaps, then
$c + s \le 3 \lfloor \log_2 n \rfloor + 1$. This weaker form is convenient when a client tracks
only an upper bound on the heap size. -/
theorem events_heapExtractMin_le_log2_size {α : Type u} [LinearOrder α] (h : MinHeap α) :
    (heapExtractMin h).time.1 + (heapExtractMin h).time.2 ≤
      3 * Nat.log2 h.data.size + 1 := by
  have he := events_heapExtractMin_le h
  have hlog := log2_mono (Nat.sub_le h.data.size 1)
  omega

end TimeM

end Cslib.Algorithms.Lean
