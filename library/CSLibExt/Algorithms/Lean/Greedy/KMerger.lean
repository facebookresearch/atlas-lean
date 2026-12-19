/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.IdealCache
import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Recursive buffered k-mergers

At height zero a merger reads two sorted inputs. At height `h+1`, one merger of height `h`
serves each group of inputs; their outputs feed circular queues, which supply a single right
merger of height `h`. Both kinds of child keep their own recursive state between calls. A step
refills each short queue once and calls the right child once. The machine has no cache parameter.

For finite inputs, an exhausted child supplies a short final batch rather than a special key.
The packed layout counts intermediate record storage, not control words. The model gives ring
addresses and their ideal-cache lines, but not the separate work, space or cache bounds for
funnelsort. It makes no padding convention for arities outside `2, 4, 16, 256, …`.

## References

* M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, *Cache-oblivious algorithms*,
  FOCS 1999, §4, invariant of a k-merger and Figure 3.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.KMerger

/-- Number of input streams at a height, starting at two and squaring at every level. -/
def arity : ℕ → ℕ
  | 0 => 2
  | h + 1 => arity h * arity h

/-- Number of records in a full invocation of a merger at height `h`: `batch h = arity h ^ 3`,
the `k³` of a `k`-merger. -/
def batch (h : ℕ) : ℕ := arity h ^ 3

theorem arity_pos (h : ℕ) : 0 < arity h := by
  induction h with
  | zero => decide
  | succ h ih => exact Nat.mul_pos ih ih

theorem batch_pos (h : ℕ) : 0 < batch h := pow_pos (arity_pos h) _

/-- The batch at height `h + 1` is the square of the batch at height `h`:
`batch (h + 1) = batch h * batch h`. -/
theorem batch_succ (h : ℕ) : batch (h + 1) = batch h * batch h := by
  simp [batch, arity, mul_pow]

/-- Intermediate buffer words in the packed layout. A parent stores the left children, then
one double-batch ring per child, then the right child. The binary merge has no internal ring. -/
def words : ℕ → ℕ
  | 0 => 0
  | h + 1 => arity h * words h + arity h * (2 * batch h) + words h

/-- Start of left child `i` inside the parent at `base`: `base + i * words h`. -/
def leftBase (h base : ℕ) (i : Fin (arity h)) : ℕ := base + i.val * words h

/-- Start of buffer `i` after the packed left children:
`base + arity h * words h + i * (2 * batch h)`. -/
def ringBase (h base : ℕ) (i : Fin (arity h)) : ℕ :=
  base + arity h * words h + i.val * (2 * batch h)

/-- Start of the single right child immediately after the buffers:
`base + arity h * words h + arity h * (2 * batch h)`. -/
def rightBase (h base : ℕ) : ℕ := base + arity h * words h + arity h * (2 * batch h)

theorem rightBase_add_words (h base : ℕ) : rightBase h base + words h = base + words (h + 1) := by
  simp [rightBase, words, Nat.add_assoc]

/-- A ring's physical front and its logical contents in FIFO order. The capacity of a ring in
an enclosing machine is twice the child batch; the initial ring has head zero and is empty. -/
structure Buffer (α : Type*) where
  /-- Offset of the front within this ring. -/
  head : ℕ
  /-- Records already produced by the left child but not consumed by the right child. -/
  ready : List α
  deriving DecidableEq, Repr

variable {α : Type*}

/-- Physical word address of the record `j` slots from the front of a buffer at `base` holding
up to `2 * q` records: `base + (head + j) % (2 * q)`, wrapping at the end of the buffer. -/
def Buffer.address (q base : ℕ) (ring : Buffer α) (j : ℕ) : ℕ :=
  base + (ring.head + j) % (2 * q)

/-- The ideal-cache line of a ring access, allowing arbitrary base alignment. -/
def Buffer.line (C : IdealCache.Config) (q base : ℕ) (ring : Buffer α) (j : ℕ) : ℕ :=
  C.lineOf (ring.address q base j)

theorem Buffer.address_range {q : ℕ} (hq : 0 < q) (base : ℕ) (ring : Buffer α) (j : ℕ) :
    base ≤ ring.address q base j ∧ ring.address q base j < base + 2 * q := by
  have hm := Nat.mod_lt (ring.head + j) (by omega : 0 < 2 * q)
  unfold Buffer.address
  omega

/-- Keep `suffix` after the right child reads the buffer, and advance the front, modulo `2 * q`,
by `ready.length - suffix.length` (truncated subtraction). When `suffix` is a suffix of `ready`, as
after a read, that is exactly the number of records removed, even when the front wraps. -/
def Buffer.afterRead (q : ℕ) (ring : Buffer α) (suffix : List α) : Buffer α :=
  ⟨(ring.head + (ring.ready.length - suffix.length)) % (2 * q), suffix⟩

/-- External streams, in order, with the unconsumed front of each stream first. -/
abbrev Streams (α : Type*) (k : ℕ) := Fin k → List α

/-- Direct two-way merge of at most `fuel` elements; preserve both remaining suffixes. On a tie
choose the left occurrence, keeping duplicate keys. No comparison with a sentinel is needed. -/
def binary [LinearOrder α] : (fuel : ℕ) → List α → List α → List α × List α × List α
  | 0, xs, ys => ([], xs, ys)
  | n + 1, [], ys => (ys.take (n + 1), [], ys.drop (n + 1))
  | n + 1, x :: xs, [] => ((x :: xs).take (n + 1), (x :: xs).drop (n + 1), [])
  | n + 1, x :: xs, y :: ys =>
    if x ≤ y then
      let (zs, us, vs) := binary n xs (y :: ys)
      (x :: zs, us, vs)
    else
      let (zs, us, vs) := binary n (x :: xs) ys
      (y :: zs, us, vs)

/-- Observable output, updated internal state and residual external inputs of one child. -/
abbrev Runner (α σ : Type*) (k : ℕ) := σ → Streams α k → List α × σ × Streams α k

/-- `s` persistent left children, their `s` FIFO rings, and one persistent right child. -/
structure Layer (α σ : Type*) (s : ℕ) where
  /-- Left child states in input-group order. -/
  left : Fin s → σ
  /-- Intermediate FIFO rings. -/
  rings : Fin s → Buffer α
  /-- Right child state. -/
  right : σ

/-- Invoke a left child once if its ring is strictly less than half full. -/
def supply {σ : Type*} {s : ℕ} (q : ℕ) (run : Runner α σ s) (left : σ)
    (ring : Buffer α) (inputs : Streams α s) : Buffer α × σ × Streams α s :=
  if ring.ready.length < q then
    let (xs, left', rest) := run left inputs
    (⟨ring.head, ring.ready ++ xs⟩, left', rest)
  else (ring, left, inputs)

/-- If a buffer holds at most `2 * q` records and one call of the left child emits at most `q`
records, then after `supply q` the buffer still holds at most `2 * q` records. -/
theorem supply_fits {σ : Type*} {s q : ℕ} (run : Runner α σ s) (left : σ) (ring : Buffer α)
    (inputs : Streams α s) (hr : ring.ready.length ≤ 2 * q)
    (hc : (run left inputs).1.length ≤ q) :
    (supply q run left ring inputs).1.ready.length ≤ 2 * q := by
  unfold supply
  split
  · simp only [List.length_append]; omega
  · exact hr

/-- Refill every short buffer, then execute the right child on those buffers. Its remaining
external inputs are the residual ring contents, not new copies of the pre-call queues. -/
def step {σ : Type*} {s : ℕ} (q : ℕ) (run : Runner α σ s) : Runner α (Layer α σ s) (s * s) :=
  fun layer inputs =>
    let cells := Vector.ofFn fun i => supply q run (layer.left i) (layer.rings i)
      (fun j => inputs (finProdFinEquiv (i, j)))
    let (xs, right, suffixes) := run layer.right (fun i => (cells.get i).1.ready)
    let rings := Vector.ofFn fun i => (cells.get i).1.afterRead q (suffixes i)
    let next := ⟨fun i => (cells.get i).2.1, rings.get, right⟩
    let tails := Vector.ofFn fun ij : Fin (s * s) => (cells.get ij.divNat).2.2 ij.modNat
    (xs, next, tails.get)

/-- Repeat a stateful call, threading both internal state and the remaining external inputs. -/
def repeatCalls {σ : Type*} {s : ℕ} (run : Runner α σ s) : ℕ → Runner α σ s
  | 0 => fun st xs => ([], st, xs)
  | n + 1 => fun st xs =>
    let (first, st', xs') := run st xs
    let (rest, last, tail) := repeatCalls run n st' xs'
    (first ++ rest, last, tail)

universe u

/-- Internal state of the recursive device. Input streams and output storage are external. -/
def State (α : Type u) : ℕ → Type u
  | 0 => PUnit
  | h + 1 => Layer α (State α h) (arity h)

/-- Initialize with empty rings, including all rings of the left and right children. -/
def empty (α : Type*) : (h : ℕ) → State α h
  | 0 => PUnit.unit
  | h + 1 => ⟨fun _ => empty α h, fun _ => ⟨0, []⟩, empty α h⟩

/-- **The k-merger of height `h`.** At arity two, run the direct merge for eight records.
At the next height, invoke the persistent children as specified by `step`, repeating exactly
one child batch of steps. A subsequent call takes both the returned state and returned streams.
Sorted inputs are the precondition for the sorted-prefix interpretation, not a pre-sorting step. -/
def invoke [LinearOrder α] : (h : ℕ) → Runner α (State α h) (arity h)
  | 0 => fun _ inputs =>
    let (xs, left, right) := binary 8 (inputs (0 : Fin 2)) (inputs (1 : Fin 2))
    (xs, PUnit.unit, fun i => if i.val = 0 then left else right)
  | h + 1 => repeatCalls (step (batch h) (invoke h)) (batch h)

/-- Even on finite inputs too short for a full batch, direct merging never returns more than
requested. -/
theorem binary_length_le [LinearOrder α] (n : ℕ) (xs ys : List α) :
    (binary n xs ys).1.length ≤ n := by
  induction n generalizing xs ys with
  | zero => simp [binary]
  | succ n ih =>
    cases xs with
    | nil => simp [binary]
    | cons x xs =>
      cases ys with
      | nil => simp [binary]
      | cons y ys =>
        by_cases h : x ≤ y
        · simpa [binary, h] using ih xs (y :: ys)
        · simpa [binary, h] using ih (x :: xs) ys

private theorem repeat_length_le {σ : Type*} {s q : ℕ} (run : Runner α σ s)
    (hc : ∀ a xs, (run a xs).1.length ≤ q) (n : ℕ) (a : σ) (xs : Streams α s) :
    (repeatCalls run n a xs).1.length ≤ n * q := by
  induction n generalizing a xs with
  | zero => simp [repeatCalls]
  | succ n ih =>
    simp only [repeatCalls, List.length_append, Nat.succ_mul]
    exact (Nat.add_le_add (hc a xs) (ih _ _)).trans_eq (Nat.add_comm _ _)

/-- No call emits more than its `k³`-record budget, including calls on arbitrary residual
states or exhausted inputs. -/
theorem invoke_length_le [LinearOrder α] (h : ℕ) (a : State α h) (xs : Streams α (arity h)) :
    (invoke h a xs).1.length ≤ batch h := by
  induction h with
  | zero => exact binary_length_le 8 _ _
  | succ h ih =>
    rw [batch_succ]
    apply repeat_length_le
    intro st streams
    exact ih _ _

end Cslib.Algorithms.Lean.KMerger
