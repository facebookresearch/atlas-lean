/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Parallel.PRAMIndexPasses
public import CSLibExt.Parallel.PRAMSortedStages
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Bool.Basic

/-!
# Cost of computing the routing information online

Use two pairs of index arrays, one pair for each request phase. Each sort sees its
phase's first array and the same external workspace. The subsequent passes see that
first array and its companion. Local registers for the sorted record, index lookup and
sorter are separate. The shifted comparisons are interleaved with the payload, so
no array of all past comparison bits is stored.
-/

@[expose] public section

namespace Cslib.Parallel.PRAM

namespace Routing.Index

open Sorting

variable {p Tsort : ℕ}

/-- One sorter workspace and two index arrays per phase, shared across all distances. -/
abbrev Storage (p w : ℕ) := Fin w ⊕ (Bool × Cell p p)

/-- A phase starts with a local key per processor and arbitrary arrays. It deposits
the records, sorts in the supplied workspace, copies, tests the neighbor, scatters and
receives. The output workspace is available to the next phase. -/
def Phase (sort : KeySorter p Tsort) (key : Fin p → ℕ ×ₗ Fin p)
    (work work' : Fin sort.workspace → Option (Entry p)) (time : ℕ) : Prop :=
  let σ := sort.order key
  let start := localState key (Equiv.refl _) (fun _ => false)
  let passes := [copy p, compareAt p 1 true, sendIndex p]
  time = 1 + sort.program.length + passes.length + 1 ∧
  (∀ input, Step (deposit p sort.workspace) start (Sum.elim input work)
    start (array key (Equiv.refl _) work)) ∧
  (∃ final, Trace sort.program (fun _ => {}) (array key (Equiv.refl _) work)
    final (array key σ work')) ∧
  (∀ spare, Trace passes (fun _ => {}) (array key σ spare)
    (localState key σ (first (tags key σ))) (tables key σ)) ∧
  Step (receiveIndex p) (fun _ => {}) (tables key σ)
    (fun k => { item := indexRecord key σ k }) (tables key σ)

private theorem phase_bound (sort : KeySorter p Tsort) (key : Fin p → ℕ ×ₗ Fin p)
    (work : Fin sort.workspace → Option (Entry p)) :
    ∃ work' t, Phase sort key work work' t ∧ t ≤ Tsort + 5 := by
  obtain ⟨final, work', h⟩ := sort.trace key work
  refine ⟨work', 1 + sort.program.length + 3 + 1,
    ⟨rfl, fun input => deposit_step key input work, ⟨final, h⟩, index_trace key _,
      receive_step key _⟩, ?_⟩
  have := sort.time
  omega

/-- Flags in the sorted registers after `n` shifted comparisons, starting from run marks. -/
def flags (x : Fin p → ℕ) : ℕ → Fin p → Bool
  | 0 => first x
  | j + 1 => accepts x (2 ^ j)

/-- Consecutive states of the sorted register pair. Only the comparison bit changes. -/
def stateAt (key : Fin p → ℕ ×ₗ Fin p) (σ : Equiv.Perm (Fin p)) (n : ℕ) : Fin p → Reg p :=
  localState key σ (flags (tags key σ) n)

/-- Read the tag field from a local record. -/
def tagOf (r : Reg p) : ℕ := (r.item.map fun v => (ofLex (ofLex v).1).1).getD 0

/-- Issue the seed and the first `n` doubling pairs from a stream of register states.
The seed consults the sorted address and head bit. Each subsequent pair uses only the
latest comparison bit, with a fixed cyclic read permutation. -/
def issueReads {α : Type*} (states : ℕ → Fin p → Reg p) : ℕ → List (PramProg α p)
  | 0 =>
    let marked i := ((states 0 i).count == 1)
    [transfer (fun i => if marked i then 2 * p + tagOf (states 0 i) else bank true i)
      false marked]
  | j + 1 => issueReads states j ++
    [shift (side j) (Equiv.refl _) (fun _ => true),
     shift (side j) (back p (2 ^ j)) (fun i => ((states (j + 1) i).count == 1))]

/-- Decode the inverse read position and write mark at the original processor, using
the two local records delivered by `receiveIndex`. -/
def issueScatter {α : Type*} (s : PramProg α p) (rd wr : Fin p → Reg p) : PramProg α p :=
  scatter s (fun i => ((rd i).item.map fun v => (ofLex (ofLex v).1).2).getD i)
    (fun i => (tagOf (wr i) == 1))

private theorem issueReads_eq {α : Type*} (key : Fin p → ℕ ×ₗ Fin p) (σ : Equiv.Perm (Fin p))
    (n : ℕ) : issueReads (α := α) (stateAt key σ) n = broadcast (tags key σ) n := by
  induction n with
  | zero =>
    simp only [issueReads, stateAt, localState, flags, Bool.toNat_beq_one, broadcast, seed]
    rfl
  | succ n ih =>
    rw [issueReads, ih, broadcast]
    simp only [stateAt, localState, flags, Bool.toNat_beq_one]

/-- Stages issued using the sorted registers and the records returned to the processors.
The arguments `σ` and `τ` specify the materialized orders of the two phases. -/
def issued {α : Type*} (s : PramProg α p) (σ τ : Equiv.Perm (Fin p)) : List (PramProg α p) :=
  issueReads (stateAt (readKey s) σ) (Nat.clog 2 p) ++
    [issueScatter s (fun k => { item := indexRecord (readKey s) σ k })
      (fun k => { item := indexRecord (writeKey s) τ k })]

/-- For any two materialized orders, the stages issued from the register fields
are exactly the statically wired stages for those orders. -/
theorem issued_eq {α : Type*} (s : PramProg α p) (σ τ : Equiv.Perm (Fin p)) :
    issued s σ τ = sortedStages s σ τ := by
  rw [issued, issueReads_eq, sortedStages]
  simp only [issueScatter, tagOf, indexRecord, Option.map_some, ofLex_toLex,
    Option.getD_some, Bool.toNat_beq_one]
  rfl

end Routing.Index

open Routing.Index Sorting

/-- With an EREW sorter of length at most `Tsort`, start from arbitrary sorter workspace
and local requests for one fixed instruction. Two phases reuse that workspace and need
four additional arrays of length `p`. Each payload doubling needs one extra comparison
round, using a single evolving register pair per sorted position. The issued stages
match the fixed schedule. Including those stages the online time is at most
`2 * Tsort + 3 * Nat.clog 2 p + 14`. The two payload banks are separate. -/
theorem priority_step_online {α : Type*} {p Tsort : ℕ} (sort : KeySorter p Tsort)
    (s : PramProg α p) (work : Fin sort.workspace → Option (Entry p)) :
    let σ := sort.order (readKey s)
    let τ := sort.order (writeKey s)
    let states := stateAt (readKey s) σ
    let mem := tables (readKey s) σ
    ∃ mid final tr tw,
      Phase sort (readKey s) work mid tr ∧ Phase sort (writeKey s) mid final tw ∧
      (∀ j < Nat.clog 2 p, Step (compareAt p (2 ^ j) false) (states j) mem (states (j + 1)) mem) ∧
      issued s σ τ = sortedStages s σ τ ∧
      Fintype.card (Storage p sort.workspace) = sort.workspace + 4 * p ∧
      tr + tw + Nat.clog 2 p + (issued s σ τ).length ≤ 2 * Tsort + 3 * Nat.clog 2 p + 14 := by
  intro σ τ states mem
  obtain ⟨mid, tr, hr, htr⟩ := phase_bound sort (readKey s) work
  obtain ⟨final, tw, hw, htw⟩ := phase_bound sort (writeKey s) mid
  refine ⟨mid, final, tr, tw, hr, hw, ?_, issued_eq s σ τ, ?_, ?_⟩
  · intro j _
    exact mask_step _ _ (flags (Routing.tags (readKey s) σ) j) _
  · simp [Storage, Cell]
    omega
  · rw [issued_eq, sortedStages_length]
    omega

end Cslib.Parallel.PRAM
