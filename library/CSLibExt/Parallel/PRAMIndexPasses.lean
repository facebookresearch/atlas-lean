/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Parallel.PRAMKeySorter
public import CSLibExt.Parallel.PRAMBroadcast

/-!
# Online routing passes

After sorting, use a second array for a copy in sorted order. The first array can then
hold a record at each original index giving its sorted position and a mark. One local
register pair retains the sorted entry and a comparison bit. A separate pair receives
the record indexed by processor. The same comparison registers can be reused at every
doubling distance.
-/

@[expose] public section

namespace Cslib.Parallel.PRAM.Routing

open Sorting

namespace Index

variable {p : ℕ}

/-- Deposit each local input record in the corresponding slot of the array. -/
def deposit (p w : ℕ) : Round p w where
  read _ _ := none
  update _ r _ := r
  store i r := r.item.map fun v => (.inl i, v)

/-- Copy sorted records from the first array to the second, retaining them locally. -/
def copy (p : ℕ) : Round p p where
  read i _ := some (.inl i)
  update _ _ v := { item := v }
  store i r := r.item.map fun v => (.inr i, v)

/-- Read position `back p d i` of the second array, using tag zero for missing records.
In head mode, flag position zero or a tag mismatch. For `d = 1` this marks run starts.
In payload mode, flag a tag match with `d ≤ i.val`. -/
def compareAt (p d : ℕ) (headMode : Bool) : Round p p where
  read i _ := some (.inr (back p d i))
  update i r v :=
    let tag (a : Option (Entry p)) := (a.map fun e => (ofLex (ofLex e).1).1).getD 0
    let flag := if headMode then decide (i.val = 0 ∨ tag v ≠ tag r.item)
      else decide (d ≤ i.val ∧ tag v = tag r.item)
    { r with count := flag.toNat }
  store _ _ := none

/-- Scatter the mark and sorted position from each local record to its original slot. -/
def sendIndex (p : ℕ) : Round p p where
  read _ _ := none
  update _ r _ := r
  store i r := r.item.map fun v =>
    let k := (ofLex v).2
    (.inl k, toLex (toLex (r.count, i), k))

/-- Retrieve the record at each original index into a fresh register pair. -/
def receiveIndex (p : ℕ) : Round p p where
  read i _ := some (.inl i)
  update _ _ v := { item := v }
  store _ _ := none

variable (key : Fin p → ℕ ×ₗ Fin p) (σ : Equiv.Perm (Fin p))

/-- The record stored at each position after sorting according to `σ`. -/
def records (i : Fin p) : Option (Entry p) := some (toLex (key (σ i), σ i))

/-- Local state at a sorted position with the current comparison result. -/
def localState (flag : Fin p → Bool) (i : Fin p) : Reg p :=
  ⟨records key σ i, (flag i).toNat⟩

/-- At original slot `k`, the record contains the head bit and the inverse position. -/
def indexRecord (k : Fin p) : Option (Entry p) :=
  some (toLex (toLex ((first (tags key σ) (σ.symm k)).toNat, σ.symm k), k))

/-- The two index arrays after scattering. The first is in original order, the second
still holds the records in sorted order. -/
def tables : Cell p p → Option (Entry p) :=
  Sum.elim (indexRecord key σ) (records key σ)

/-- From local tagged requests, one exclusive round initializes the sorter's input.
The initial array and workspace are arbitrary, and the workspace is preserved. -/
theorem deposit_step {w : ℕ} (input : Fin p → Option (Entry p)) (work : Fin w → Option (Entry p)) :
    let start := localState key (Equiv.refl _) (fun _ => false)
    Step (deposit p w) start (Sum.elim input work) start (array key (Equiv.refl _) work) := by
  refine ⟨by simp [deposit], by simp [deposit, localState, records]; grind, by simp [deposit],
    fun _ => rfl, ?_, ?_⟩
  · intro i a v h
    cases h
    rfl
  · intro a h
    cases a with
    | inl i => exact False.elim (h i _ rfl)
    | inr i => rfl

private theorem copy_step (spare : Fin p → Option (Entry p)) :
    Step (copy p) (fun _ => {}) (array key σ spare) (localState key σ (fun _ => false))
      (array key σ (records key σ)) := by
  refine ⟨by simp [copy], by simp [copy, localState, records]; grind,
    by simp [copy, localState, records], fun _ => rfl, ?_, ?_⟩
  · intro i a v h
    cases h
    rfl
  · intro a h
    cases a with
    | inl i => rfl
    | inr i => exact False.elim (h i _ rfl)

private theorem compare_step (left : Fin p → Option (Entry p)) (flag : Fin p → Bool)
    (d : ℕ) (mode : Bool) :
    let mem := Sum.elim left (records key σ)
    let result := if mode then
        fun i => decide (i.val = 0 ∨ tags key σ (back p d i) ≠ tags key σ i)
      else accepts (tags key σ) d
    Step (compareAt p d mode) (localState key σ flag) mem (localState key σ result) mem := by
  refine ⟨?_, by simp [compareAt], by simp [compareAt], ?_, by simp [compareAt],
    fun _ _ => rfl⟩
  · intro i j a hi hj
    exact (back p d).injective (Sum.inr.inj (Option.some.inj (hi.trans hj.symm)))
  · intro i
    cases mode <;> rfl

private theorem send_step :
    let r := localState key σ (first (tags key σ))
    Step (sendIndex p) r (array key σ (records key σ)) r (tables key σ) := by
  refine ⟨by simp [sendIndex], ?_, by simp [sendIndex], fun _ => rfl, ?_, ?_⟩
  · intro i j a u v hi hj
    simp only [sendIndex, localState, records, Option.map_some, ofLex_toLex, Option.some.injEq,
      Prod.mk.injEq] at hi hj
    exact σ.injective (Sum.inl.inj (hi.1.trans hj.1.symm))
  · intro i a v h
    cases h
    simp [tables, indexRecord, localState, records]
  · intro a h
    cases a with
    | inl k =>
      apply False.elim
      apply h (σ.symm k) (toLex (toLex ((first (tags key σ) (σ.symm k)).toNat, σ.symm k), k))
      simp [sendIndex, localState, records]
    | inr i => rfl

/-- For any output permutation and spare array, copying, comparing with the left
neighbor and scattering take three exclusive rounds. The sorted registers retain
the marks and the resulting tables contain the inverse positions and head bits. -/
theorem index_trace (spare : Fin p → Option (Entry p)) :
    Trace [copy p, compareAt p 1 true, sendIndex p] (fun _ => {}) (array key σ spare)
      (localState key σ (first (tags key σ))) (tables key σ) :=
  .cons (copy_step key σ spare)
    (.cons (compare_step key σ (records key σ) (fun _ => false) 1 true)
      (.cons (send_step key σ) .nil))

/-- A fourth round retrieves inverse positions and head bits at the processors.
The tables remain available for later shifted reads. -/
theorem receive_step :
    Step (receiveIndex p) (fun _ => {}) (tables key σ)
      (fun k => { item := indexRecord key σ k }) (tables key σ) := by
  simp [Step, receiveIndex, tables]

/-- A single exclusive shifted read replaces any previous flags by the exact guards
for a payload doubling at distance `d`. The sorted records and both tables persist. -/
theorem mask_step (flag : Fin p → Bool) (d : ℕ) :
    Step (compareAt p d false) (localState key σ flag) (tables key σ)
      (localState key σ (accepts (tags key σ) d)) (tables key σ) :=
  compare_step key σ (indexRecord key σ) flag d false

end Index

end Cslib.Parallel.PRAM.Routing
