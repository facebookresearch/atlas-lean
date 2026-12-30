/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergeAtSafety
public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Policy.MergeForceCollapsePreservation

@[expose] public section

/-!
# `merge_force_collapse` safety

This module traces the neighboring pending-run reads performed by the reviewed
sequential Lean transcription of `merge_force_collapse` and composes them with
the complete trace of each delegated `merge_at` call.  This is an exact order
claim about the Lean model; it does not impose an evaluation order on the two
operands of C's `<` operator.  The public safety theorem proves that the
pending-depth fuel supplied by the transcription is adequate for every
nonempty valid layout.
-/

namespace CPythonListsort

universe u v

variable {κ : Type u} {ν : Type v}

set_option backward.privateInPublic true in
private def mergeForceCollapseSuccessResult (state : MergeState κ ν) :
    MergeForceCollapseResult κ ν :=
  { state := state, returnCode := 0, fuelExhausted := false }

set_option backward.privateInPublic true in
private def mergeForceCollapseOutOfFuelResult (state : MergeState κ ν) :
    MergeForceCollapseResult κ ν :=
  { state := state, returnCode := -1, fuelExhausted := true }

set_option backward.privateInPublic true in
private def mergeForceCollapseFromMergeAt (result : MergeAtResult κ ν) :
    MergeForceCollapseResult κ ν :=
  { state := result.state
    returnCode := result.returnCode
    fuelExhausted := result.fuelExhausted }

/-- Traced form of the source's merge-position choice.  When there are at
least three pending runs, the reviewed sequential Lean model records the lower
neighbor and then the upper neighbor.  This is not a claim about C operand
evaluation order. -/
def forceCollapseIndexTraced? (state : MergeState κ ν) : TraceResult Nat :=
  if 1 < state.pending.size then
    let i := state.pending.size - 2
    if 0 < i then
      (TraceResult.pendingRunRead? state (Int.ofNat (i - 1))).bind fun previous =>
        (TraceResult.pendingRunRead? state (Int.ofNat (i + 1))).map fun following =>
          if previous.len.slt following.len then i - 1 else i
    else
      TraceResult.pure i
  else
    TraceResult.failure

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Fuel-bounded traced collapse loop.  Exhaustion is observable both in its
result and in the trace. -/
def mergeForceCollapseLoopTraced? :
    Nat → MergeState κ ν → TraceResult (MergeForceCollapseResult κ ν)
  | 0, state =>
      if state.pending.size ≤ 1 then
        TraceResult.pure (mergeForceCollapseSuccessResult state)
      else
        (TraceResult.pure
          (mergeForceCollapseOutOfFuelResult state)).markFuelExhausted
  | fuel + 1, state =>
      if 1 < state.pending.size then
        (forceCollapseIndexTraced? state).bind fun i =>
          (mergeAtTraced? state i).bind fun merged =>
            if merged.returnCode = 0 ∧ !merged.fuelExhausted then
              mergeForceCollapseLoopTraced? fuel merged.state
            else
              TraceResult.pure (mergeForceCollapseFromMergeAt merged)
      else
        TraceResult.pure (mergeForceCollapseSuccessResult state)

/-- Fully traced `merge_force_collapse` evaluator. -/
def mergeForceCollapseTraced? (state : MergeState κ ν) :
    TraceResult (MergeForceCollapseResult κ ν) :=
  mergeForceCollapseLoopTraced? state.pending.size state

private theorem pendingRunRead_ofNat_safe (state : MergeState κ ν) (index : Nat)
    (hindex : index < state.pending.size) :
    MovementTraceSafe
      (TraceResult.pendingRunRead? state (Int.ofNat index)) :=
  pendingRunRead_safe state (Int.ofNat index) ⟨Int.natCast_nonneg _, hindex⟩

private theorem bind_result_safe {α β} {current : TraceResult α} {next : α → TraceResult β}
    {value : α} {result : β} (hvalue : current.result = some value)
    (hsafe : MovementTraceSafe current)
    (hnext : (next value).result = some result ∧ MovementTraceSafe (next value)) :
    (current.bind next).result = some result ∧ MovementTraceSafe (current.bind next) :=
  ⟨(TraceResult.bind_result_of_eq_some current next value hvalue).trans hnext.1,
    MovementTraceSafe.bind current next value hvalue hsafe hnext.2⟩

private theorem forceCollapseIndexTraced_of_two (state : MergeState κ ν)
    (hsize : state.pending.size = 2) :
    forceCollapseIndexTraced? state = TraceResult.pure 0 := by
  simp [forceCollapseIndexTraced?, hsize]

/-- With at least three pending runs, the selector safely reads the lower
neighbor and then the upper neighbor. It selects the lower pair exactly when
the lower neighbor's length is smaller under signed comparison. -/
private theorem forceCollapseIndexTraced_of_three (state : MergeState κ ν)
    (hthree : 2 < state.pending.size) :
    (forceCollapseIndexTraced? state).trace =
      (TraceResult.pendingRunRead? state (Int.ofNat (state.pending.size - 2 - 1))).trace.compose
        (TraceResult.pendingRunRead? state (Int.ofNat (state.pending.size - 2 + 1))).trace ∧
    (forceCollapseIndexTraced? state).result =
      some (if state.pending[state.pending.size - 2 - 1].len.slt
          state.pending[state.pending.size - 2 + 1].len then
        state.pending.size - 2 - 1 else state.pending.size - 2) ∧
    MovementTraceSafe (forceCollapseIndexTraced? state) := by
  have hmany : 1 < state.pending.size := by omega
  have hpositive : 0 < state.pending.size - 2 := by omega
  have hlower : state.pending.size - 2 - 1 < state.pending.size := by omega
  have hupper : state.pending.size - 2 + 1 < state.pending.size := by omega
  have hprevious := TraceResult.pendingRunRead_result_of_bounds state _ hlower
  simp only [forceCollapseIndexTraced?, hmany, hpositive, ↓reduceIte]
  constructor
  · rw [TraceResult.trace_bind, hprevious]
    rfl
  · refine bind_result_safe hprevious (pendingRunRead_ofNat_safe state _ hlower) ?_
    refine ⟨?_, MovementTraceSafe.map _ _ (pendingRunRead_ofNat_safe state _ hupper)⟩
    change Option.map _ _ = _
    rw [TraceResult.pendingRunRead_result_of_bounds state _ hupper]
    rfl

/-- Erasing the selector trace recovers the reviewed transcription exactly. -/
@[simp]
theorem erase_forceCollapseIndexTraced (state : MergeState κ ν) :
    (forceCollapseIndexTraced? state).erase = forceCollapseIndex? state := by
  unfold forceCollapseIndexTraced? forceCollapseIndex?
  by_cases hmany : 1 < state.pending.size
  · by_cases hpositive : 0 < state.pending.size - 2
    · have hnonneg (i : Nat) : 0 ≤ Int.ofNat i := Int.natCast_nonneg _
      simp only [hmany, hpositive, ↓reduceIte, TraceResult.erase_bind, TraceResult.erase_map,
        TraceResult.erase_pendingRunRead, hnonneg, Option.map_eq_bind, Function.comp_def,
        apply_ite some]
      rfl
    · simp [hmany, hpositive]
  · simp [hmany]

/-- The neighboring-length selector performs ordinary pending-stack reads but
never emits a merge-memory lifecycle boundary. -/
theorem forceCollapseIndexTraced_memoryEvents_eq_nil
    (state : MergeState κ ν) :
    (forceCollapseIndexTraced? state).trace.memoryEvents = [] := by
  by_cases hthree : 2 < state.pending.size
  · rw [(forceCollapseIndexTraced_of_three state hthree).1]
    rfl
  by_cases hmany : 1 < state.pending.size
  · rw [forceCollapseIndexTraced_of_two state (by omega)]
    rfl
  · rw [forceCollapseIndexTraced?, ite_eq_right hmany]
    rfl

/-- The event-free selector is the identity merge-memory segment on its
caller's concrete storage snapshot. -/
theorem forceCollapseIndexTraced_memorySegment
    (state : MergeState κ ν) :
    (forceCollapseIndexTraced? state).trace.MergeMemorySegment
      (MergeMemorySnapshot.ofState state)
      (MergeMemorySnapshot.ofState state) := by
  refine ⟨[], ?_, ?_⟩
  · simpa using forceCollapseIndexTraced_memoryEvents_eq_nil state
  · rfl

/-- On every loop iteration the selector succeeds, reads only live pending
entries, and returns exactly one of CPython's two allowed merge positions. -/
theorem forceCollapseIndexTraced_safe (state : MergeState κ ν)
    (hmany : 1 < state.pending.size) :
    ∃ i,
      (forceCollapseIndexTraced? state).result = some i ∧
      MovementTraceSafe (forceCollapseIndexTraced? state) ∧
      (forceCollapseIndexTraced? state).erase = forceCollapseIndex? state ∧
      (i + 2 = state.pending.size ∨ i + 3 = state.pending.size) := by
  by_cases hthree : 2 < state.pending.size
  · obtain ⟨_, hresult, hsafe⟩ := forceCollapseIndexTraced_of_three state hthree
    refine ⟨_, hresult, hsafe, erase_forceCollapseIndexTraced state, ?_⟩
    split_ifs <;> omega
  · have hsize : state.pending.size = 2 := by omega
    have herase := erase_forceCollapseIndexTraced state
    rw [forceCollapseIndexTraced_of_two state hsize] at herase ⊢
    exact ⟨0, rfl, MovementTraceSafe.pure _, herase, Or.inl hsize.symm⟩

/-- With at least three pending runs, the selector observes precisely the two
neighboring lengths in the reviewed sequential Lean transcription's order.
This does not assert a C-language operand evaluation order. -/
theorem forceCollapseIndexTraced_neighbor_access_order
    (state : MergeState κ ν) (hthree : 2 < state.pending.size) :
    (forceCollapseIndexTraced? state).trace.accesses =
      [{ kind := .read, region := .pendingRuns,
          index := Int.ofNat (state.pending.size - 3),
          extent := state.pending.size },
       { kind := .read, region := .pendingRuns,
          index := Int.ofNat (state.pending.size - 1),
          extent := state.pending.size }] := by
  rw [(forceCollapseIndexTraced_of_three state hthree).1,
    show state.pending.size - 2 - 1 = state.pending.size - 3 by omega,
    show state.pending.size - 2 + 1 = state.pending.size - 1 by omega]
  rfl

/-- A two-run stack takes the top-pair branch without reading neighboring
length records; the delegated `merge_at` performs its own traced accesses. -/
theorem forceCollapseIndexTraced_two_runs
    (state : MergeState κ ν) (hsize : state.pending.size = 2) :
    (forceCollapseIndexTraced? state).result = some 0 ∧
      (forceCollapseIndexTraced? state).trace.accesses = [] := by
  rw [forceCollapseIndexTraced_of_two state hsize]
  exact ⟨rfl, rfl⟩

/-- The trace of a successful iteration contains the selector observations,
the complete delegated `merge_at` trace, and the recursive trace in exactly
that order. -/
theorem mergeForceCollapseLoopTraced_merge_trace_order
    (fuel : Nat) (state : MergeState κ ν) (i : Nat)
    (merged : MergeAtResult κ ν)
    (hmany : 1 < state.pending.size)
    (hindex : (forceCollapseIndexTraced? state).result = some i)
    (hmerge : (mergeAtTraced? state i).result = some merged)
    (hsuccess : merged.returnCode = 0 ∧ !merged.fuelExhausted) :
    (mergeForceCollapseLoopTraced? (fuel + 1) state).trace =
      (forceCollapseIndexTraced? state).trace.compose
        ((mergeAtTraced? state i).trace.compose
          (mergeForceCollapseLoopTraced? fuel merged.state).trace) := by
  simp only [mergeForceCollapseLoopTraced?, hmany, if_true,
    TraceResult.trace_bind, hindex, hmerge]
  rw [if_pos hsuccess]

/-- Replacing one selected adjacent pair by one merged run decrements the
pending depth by exactly one, so predecessor fuel is exactly the next depth. -/
theorem mergeForceCollapseLoop_fuel_tracks_merge
    (fuel : Nat) (state afterState : MergeState κ ν)
    (before after : List PendingRun) (left right merged : PendingRun)
    (hfuel : fuel + 1 = state.pending.size)
    (hbefore :
      state.pending.toList = before ++ left :: right :: after)
    (hafter :
      afterState.pending.toList = before ++ merged :: after) :
    fuel = afterState.pending.size := by
  have hbeforeSize := congrArg List.length hbefore
  have hafterSize := congrArg List.length hafter
  simp only [Array.length_toList, List.length_append,
    List.length_cons] at hbeforeSize hafterSize
  omega

private theorem mergeForceCollapseLoopTraced_of_small (fuel : Nat) (state : MergeState κ ν)
    (hsmall : state.pending.size ≤ 1) :
    mergeForceCollapseLoopTraced? fuel state =
      TraceResult.pure (mergeForceCollapseSuccessResult state) := by
  cases fuel with
  | zero => rw [mergeForceCollapseLoopTraced?, ite_eq_left hsmall]
  | succ => rw [mergeForceCollapseLoopTraced?, ite_eq_right (not_lt_of_ge hsmall)]

/-- A positive-fuel singleton execution is the normal success arm: it performs
no indexed access and does not mark fuel exhaustion. -/
theorem mergeForceCollapseLoopTraced_singleton_no_access
    (fuel : Nat) (state : MergeState κ ν)
    (hsize : state.pending.size = 1) :
    (mergeForceCollapseLoopTraced? (fuel + 1) state).result.map
        (fun result => (result.returnCode, result.fuelExhausted)) =
      some (0, false) ∧
    (mergeForceCollapseLoopTraced? (fuel + 1) state).trace.accesses = [] ∧
    (mergeForceCollapseLoopTraced? (fuel + 1)
      state).trace.fuelExhausted = false := by
  rw [mergeForceCollapseLoopTraced_of_small _ state hsize.le]
  exact ⟨rfl, rfl, rfl⟩

/-- The complete evaluator's empty and singleton fast paths both succeed
without indexed accesses or a synthetic fuel marker. -/
theorem mergeForceCollapseTraced_small_no_access
    (state : MergeState κ ν) (hsmall : state.pending.size ≤ 1) :
    (mergeForceCollapseTraced? state).result.map
        (fun result => (result.returnCode, result.fuelExhausted)) =
      some (0, false) ∧
    (mergeForceCollapseTraced? state).trace.accesses = [] ∧
    (mergeForceCollapseTraced? state).trace.fuelExhausted = false := by
  rw [mergeForceCollapseTraced?, mergeForceCollapseLoopTraced_of_small _ state hsmall]
  exact ⟨rfl, rfl, rfl⟩

/-- The independently observable zero-fuel arm erases to the same exhausted
result as the reviewed loop transcription. -/
@[simp]
theorem erase_mergeForceCollapseLoopTraced_zero
    (state : MergeState κ ν) :
    (mergeForceCollapseLoopTraced? 0 state).erase =
      mergeForceCollapseLoop? 0 state := by
  simp only [mergeForceCollapseLoopTraced?, mergeForceCollapseLoop?]
  by_cases hsmall : state.pending.size ≤ 1
  · rw [if_pos hsmall, if_pos hsmall, TraceResult.erase_pure]
    rfl
  · rw [if_neg hsmall, if_neg hsmall,
      TraceResult.erase_markFuelExhausted, TraceResult.erase_pure]
    rfl

/-- State fields which the collapse loop is forbidden to mutate. -/
structure MergeForceCollapseStableFrame
    (before after : MergeState κ ν) : Prop where
  listlen : after.listlen = before.listlen
  basekeys : after.basekeys = before.basekeys
  dataSize : after.data.entries.size = before.data.entries.size
  tempValuesMode : after.a.hasValues = before.a.hasValues
  comparator : after.key_compare = before.key_compare
  mrCurrent : after.mr_current = before.mr_current
  mrE : after.mr_e = before.mr_e
  mrMask : after.mr_mask = before.mr_mask

namespace MergeForceCollapseStableFrame

theorem refl (state : MergeState κ ν) :
    MergeForceCollapseStableFrame state state := by
  constructor <;> rfl

theorem trans {first second third : MergeState κ ν}
    (hfirst : MergeForceCollapseStableFrame first second)
    (hsecond : MergeForceCollapseStableFrame second third) :
    MergeForceCollapseStableFrame first third := by
  exact
    { listlen := hsecond.listlen.trans hfirst.listlen
      basekeys := hsecond.basekeys.trans hfirst.basekeys
      dataSize := hsecond.dataSize.trans hfirst.dataSize
      tempValuesMode := hsecond.tempValuesMode.trans hfirst.tempValuesMode
      comparator := hsecond.comparator.trans hfirst.comparator
      mrCurrent := hsecond.mrCurrent.trans hfirst.mrCurrent
      mrE := hsecond.mrE.trans hfirst.mrE
      mrMask := hsecond.mrMask.trans hfirst.mrMask }

theorem of_mergeAt {before after : MergeState κ ν}
    (h : MergeAtStableFrame before after) :
    MergeForceCollapseStableFrame before after := by
  exact
    { listlen := h.listlen
      basekeys := h.basekeys
      dataSize := h.dataSize
      tempValuesMode := h.tempValuesMode
      comparator := h.comparator
      mrCurrent := h.mrCurrent
      mrE := h.mrE
      mrMask := h.mrMask }

end MergeForceCollapseStableFrame

private structure MergeForceCollapseLoopSafetyPost
    (pre : MergeState κ ν) (scanned fuel : Nat)
    (result : MergeForceCollapseResult κ ν) : Prop where
  resultEq :
    (mergeForceCollapseLoopTraced? fuel pre).result = some result
  returnCode : result.returnCode = 0
  resultFuel : result.fuelExhausted = false
  traceSafe : MovementTraceSafe (mergeForceCollapseLoopTraced? fuel pre)
  exactErasure :
    (mergeForceCollapseLoopTraced? fuel pre).erase =
      mergeForceCollapseLoop? fuel pre
  tempInvariant : TempStorageInv result.state.a result.state.alloced
  tempLive : result.state.a.Live
  valuesMode :
    SortSlice.ValuesModeInvariant result.state.a.hasValues result.state.data
  hasValuesFrame : result.state.a.hasValues = pre.a.hasValues
  memoryEventsValid :
    (mergeForceCollapseLoopTraced? fuel pre).trace.memoryEventsValid
      pre.a.hasValues
  onlyMergeMemoryEvents :
    (mergeForceCollapseLoopTraced? fuel pre).trace.onlyMergeMemoryEvents
  memoryEventsBounded :
    (MergeMemorySnapshot.ofState pre).PhysicalBound →
      (mergeForceCollapseLoopTraced? fuel pre).trace.mergeMemoryEventsBounded
  physicalSlotsBound :
    (MergeMemorySnapshot.ofState pre).PhysicalBound →
      (MergeMemorySnapshot.ofState result.state).PhysicalBound
  memorySegment :
    (mergeForceCollapseLoopTraced? fuel pre).trace.MergeMemorySegment
      (MergeMemorySnapshot.ofState pre)
      (MergeMemorySnapshot.ofState result.state)
  stableFrame : MergeForceCollapseStableFrame pre result.state
  pendingLayout : PendingLayout result.state scanned
  singleton : ∃ run, result.state.pending.toList = [run]

private theorem mergeForceCollapseLoopTraced_safe
    (fuel : Nat) (state : MergeState κ ν) (scanned : Nat)
    (hfuel : fuel = state.pending.size)
    (hmax : state.listlen.toNat ≤ PY_LIST_MAX)
    (hnonempty : state.pending.toList ≠ [])
    (hlayout : PendingLayout state scanned)
    (hInv : TempStorageInv state.a state.alloced)
    (hLive : state.a.Live)
    (hMode : SortSlice.ValuesModeInvariant state.a.hasValues state.data) :
    ∃ result,
      MergeForceCollapseLoopSafetyPost state scanned fuel result := by
  induction fuel generalizing state with
  | zero =>
      have hsizePositive : 0 < state.pending.size := by
        have := List.length_pos_of_ne_nil hnonempty
        simpa using this
      omega
  | succ remaining ih =>
      by_cases hmany : 1 < state.pending.size
      · rcases forceCollapseIndexTraced_safe state hmany with
          ⟨i, hindexResult, hindexSafe, hindexErasure, hposition⟩
        rcases mergeAt_safe state scanned i hlayout hmax hposition hInv hLive
            hMode with ⟨merged, hmerge⟩
        have hmergeSafe : MovementTraceSafe (mergeAtTraced? state i) :=
          ⟨hmerge.traceFuel, hmerge.noPushes, hmerge.accessesInBounds,
            hmerge.tempAccessesLive⟩
        have hindexRaw : forceCollapseIndex? state = some i :=
          hindexErasure.symm.trans hindexResult
        have hmergeRaw : mergeAt? state i = some merged :=
          hmerge.exactErasure.symm.trans hmerge.resultEq
        rcases mergeAt_preserves_pendingLayout state scanned i merged hlayout
            hmergeRaw with
          ⟨before, left, right, after, hbeforeLength, hbeforePending,
            hafterPending, _hleftNonnegative, _hleftPositive,
            _hrightNonnegative, _hrightPositive, _hadjacent, _hsum,
            hmergedLayout⟩
        have hnextFuel : remaining = merged.state.pending.size :=
          mergeForceCollapseLoop_fuel_tracks_merge remaining state
            merged.state before after left right
            ({ left with len := left.len + right.len } : PendingRun)
            hfuel hbeforePending hafterPending
        have hmergedNonempty : merged.state.pending.toList ≠ [] := by
          rw [hafterPending]
          simp
        have hmergedMax : merged.state.listlen.toNat ≤ PY_LIST_MAX := by
          rw [hmerge.stableFrame.listlen]
          exact hmax
        rcases ih merged.state hnextFuel hmergedMax hmergedNonempty
            hmergedLayout hmerge.tempInvariant hmerge.tempLive
            hmerge.valuesMode with ⟨result, hrest⟩
        have hsuccess :
            merged.returnCode = 0 ∧ !merged.fuelExhausted := by
          exact ⟨hmerge.returnCode, by simp [hmerge.resultFuel]⟩
        have hloop :
            (mergeForceCollapseLoopTraced? (remaining + 1) state).result = some result ∧
            MovementTraceSafe (mergeForceCollapseLoopTraced? (remaining + 1) state) := by
          rw [mergeForceCollapseLoopTraced?, ite_eq_left hmany]
          refine bind_result_safe hindexResult hindexSafe ?_
          refine bind_result_safe hmerge.resultEq hmergeSafe ?_
          rw [ite_eq_left hsuccess]
          exact ⟨hrest.resultEq, hrest.traceSafe⟩
        have htraceOrder := mergeForceCollapseLoopTraced_merge_trace_order remaining state i
          merged hmany hindexResult hmerge.resultEq hsuccess
        have hmemoryEvents {P : MergeMemoryEvent → Prop}
            (hfirst : ∀ e ∈ (mergeAtTraced? state i).trace.memoryEvents, P e)
            (hlater : ∀ e ∈ (mergeForceCollapseLoopTraced? remaining
              merged.state).trace.memoryEvents, P e) :
            ∀ e ∈ (mergeForceCollapseLoopTraced? (remaining + 1) state).trace.memoryEvents,
              P e := by
          rw [htraceOrder, AccessTrace.memoryEvents_compose,
            forceCollapseIndexTraced_memoryEvents_eq_nil, List.nil_append,
            AccessTrace.memoryEvents_compose]
          exact List.forall_mem_append.mpr ⟨hfirst, hlater⟩
        refine ⟨result, ?_⟩
        exact
          { resultEq := hloop.1
            returnCode := hrest.returnCode
            resultFuel := hrest.resultFuel
            traceSafe := hloop.2
            exactErasure := by
              refine hloop.1.trans ?_
              simp only [mergeForceCollapseLoop?, ite_eq_left hmany, hindexRaw, hmergeRaw,
                ite_eq_left hsuccess]
              exact hrest.resultEq.symm.trans hrest.exactErasure
            tempInvariant := hrest.tempInvariant
            tempLive := hrest.tempLive
            valuesMode := hrest.valuesMode
            hasValuesFrame := hrest.hasValuesFrame.trans
              hmerge.hasValuesFrame
            memoryEventsValid := by
              refine hmemoryEvents hmerge.memoryEventsValid ?_
              rw [← hmerge.hasValuesFrame]
              exact hrest.memoryEventsValid
            onlyMergeMemoryEvents :=
              hmemoryEvents hmerge.onlyMergeMemoryEvents hrest.onlyMergeMemoryEvents
            memoryEventsBounded := fun hbound =>
              hmemoryEvents (hmerge.memoryEventsBounded hbound)
                (hrest.memoryEventsBounded (hmerge.physicalSlotsBound hbound))
            physicalSlotsBound := by
              intro hbound
              exact hrest.physicalSlotsBound
                (hmerge.physicalSlotsBound hbound)
            memorySegment := by
              rw [htraceOrder]
              exact AccessTrace.mergeMemorySegment_compose _ _ _ _ _
                (forceCollapseIndexTraced_memorySegment state)
                (AccessTrace.mergeMemorySegment_compose _ _ _ _ _
                  hmerge.memorySegment hrest.memorySegment)
            stableFrame :=
              (MergeForceCollapseStableFrame.of_mergeAt hmerge.stableFrame).trans
                hrest.stableFrame
            pendingLayout := hrest.pendingLayout
            singleton := hrest.singleton }
      · have hsizeOne : state.pending.size = 1 := by omega
        have hlistLength : state.pending.toList.length = 1 := by
          simpa only [Array.length_toList] using hsizeOne
        have hdone := mergeForceCollapseLoopTraced_of_small (remaining + 1) state hsizeOne.le
        have htrace : (mergeForceCollapseLoopTraced? (remaining + 1) state).trace =
            AccessTrace.empty := congrArg TraceResult.trace hdone
        refine ⟨mergeForceCollapseSuccessResult state, ?_⟩
        exact
          { resultEq := congrArg TraceResult.result hdone
            returnCode := rfl
            resultFuel := rfl
            traceSafe := by rw [hdone]; exact MovementTraceSafe.pure _
            exactErasure := by
              rw [hdone, mergeForceCollapseLoop?, ite_eq_right hmany]
              rfl
            tempInvariant := hInv
            tempLive := hLive
            valuesMode := hMode
            hasValuesFrame := rfl
            memoryEventsValid := by simp [htrace]
            onlyMergeMemoryEvents := by simp [htrace]
            memoryEventsBounded := by simp [htrace]
            physicalSlotsBound := fun hbound => hbound
            memorySegment := by
              rw [htrace]
              exact ⟨[], rfl, rfl⟩
            stableFrame := MergeForceCollapseStableFrame.refl state
            pendingLayout := hlayout
            singleton := List.length_eq_one_iff.mp hlistLength }

/-- Full public postcondition for a source-admitted final collapse. -/
structure MergeForceCollapseSafetyPost
    (pre : MergeState κ ν) (scanned : Nat)
    (result : MergeForceCollapseResult κ ν) : Prop where
  resultEq : (mergeForceCollapseTraced? pre).result = some result
  returnCode : result.returnCode = 0
  resultFuel : result.fuelExhausted = false
  traceFuel :
    (mergeForceCollapseTraced? pre).trace.fuelExhausted = false
  accessesInBounds :
    (mergeForceCollapseTraced? pre).trace.allAccessesInBounds
  tempAccessesLive :
    (mergeForceCollapseTraced? pre).trace.tempPayloadAccessesLive
  noPushes : (mergeForceCollapseTraced? pre).trace.pushDepths = []
  exactErasure :
    (mergeForceCollapseTraced? pre).erase = mergeForceCollapse? pre
  tempInvariant : TempStorageInv result.state.a result.state.alloced
  tempLive : result.state.a.Live
  valuesMode :
    SortSlice.ValuesModeInvariant result.state.a.hasValues result.state.data
  hasValuesFrame : result.state.a.hasValues = pre.a.hasValues
  memoryEventsValid :
    (mergeForceCollapseTraced? pre).trace.memoryEventsValid pre.a.hasValues
  onlyMergeMemoryEvents :
    (mergeForceCollapseTraced? pre).trace.onlyMergeMemoryEvents
  memoryEventsBounded :
    (MergeMemorySnapshot.ofState pre).PhysicalBound →
      (mergeForceCollapseTraced? pre).trace.mergeMemoryEventsBounded
  physicalSlotsBound :
    (MergeMemorySnapshot.ofState pre).PhysicalBound →
      (MergeMemorySnapshot.ofState result.state).PhysicalBound
  memorySegment :
    (mergeForceCollapseTraced? pre).trace.MergeMemorySegment
      (MergeMemorySnapshot.ofState pre)
      (MergeMemorySnapshot.ofState result.state)
  stableFrame : MergeForceCollapseStableFrame pre result.state
  pendingLayout : PendingLayout result.state scanned
  singleton : ∃ run, result.state.pending.toList = [run]
  finalRun : ∃ run,
    result.state.pending.toList = [run] ∧
      run.base = pre.basekeys ∧
      run.endIndex = pre.basekeys + scanned

/-- End-to-end safety of `merge_force_collapse` on its source-admitted domain.
The pending depth is adequate fuel, all selector and delegated accesses remain
in bounds, temporary payload accesses observe live backing, and the final
state retains the active storage and values-mode invariants. -/
theorem mergeForceCollapse_safe
    (state : MergeState κ ν) (scanned : Nat)
    (hmax : state.listlen.toNat ≤ PY_LIST_MAX)
    (hnonempty : state.pending.toList ≠ [])
    (hlayout : PendingLayout state scanned)
    (hInv : TempStorageInv state.a state.alloced)
    (hLive : state.a.Live)
    (hMode : SortSlice.ValuesModeInvariant state.a.hasValues state.data) :
    ∃ result, MergeForceCollapseSafetyPost state scanned result := by
  rcases mergeForceCollapseLoopTraced_safe state.pending.size state scanned rfl
      hmax hnonempty hlayout hInv hLive hMode with ⟨result, hresult⟩
  have hraw : mergeForceCollapse? state = some result := by
    unfold mergeForceCollapse?
    rw [← hresult.exactErasure]
    exact hresult.resultEq
  rcases mergeForceCollapse_preserves_pendingLayout state scanned result
      hnonempty hlayout hraw hresult.returnCode hresult.resultFuel with
    ⟨_hlistlen, _hbasekeys, _hdataSize, _hresultLayout, run,
      hpending, hbase, hend⟩
  refine ⟨result, ?_⟩
  exact
    { resultEq := hresult.resultEq
      returnCode := hresult.returnCode
      resultFuel := hresult.resultFuel
      traceFuel := hresult.traceSafe.fuel
      accessesInBounds := hresult.traceSafe.bounds
      tempAccessesLive := hresult.traceSafe.tempLive
      noPushes := hresult.traceSafe.noPushes
      exactErasure := hresult.exactErasure
      tempInvariant := hresult.tempInvariant
      tempLive := hresult.tempLive
      valuesMode := hresult.valuesMode
      hasValuesFrame := hresult.hasValuesFrame
      memoryEventsValid := hresult.memoryEventsValid
      onlyMergeMemoryEvents := hresult.onlyMergeMemoryEvents
      memoryEventsBounded := hresult.memoryEventsBounded
      physicalSlotsBound := hresult.physicalSlotsBound
      memorySegment := hresult.memorySegment
      stableFrame := hresult.stableFrame
      pendingLayout := hresult.pendingLayout
      singleton := hresult.singleton
      finalRun := ⟨run, hpending, hbase, hend⟩ }

/-- On the source-admitted domain, erasing the genuine composed trace recovers
the reviewed `mergeForceCollapse?` execution exactly.  The scope is explicit:
the delegated `merge_at` safety contract establishes its own exact erasure on
the same invariant-bearing call path. -/
theorem erase_mergeForceCollapseTraced_of_admitted
    (state : MergeState κ ν) (scanned : Nat)
    (hmax : state.listlen.toNat ≤ PY_LIST_MAX)
    (hnonempty : state.pending.toList ≠ [])
    (hlayout : PendingLayout state scanned)
    (hInv : TempStorageInv state.a state.alloced)
    (hLive : state.a.Live)
    (hMode : SortSlice.ValuesModeInvariant state.a.hasValues state.data) :
    (mergeForceCollapseTraced? state).erase = mergeForceCollapse? state := by
  rcases mergeForceCollapse_safe state scanned hmax hnonempty hlayout hInv
      hLive hMode with ⟨_result, hresult⟩
  exact hresult.exactErasure

/-! ## Branch and failure anti-vacuity regressions -/

set_option backward.privateInPublic true in
private def forceCollapseTwoRegressionState : MergeState Nat Nat :=
  { min_gallop := MIN_GALLOP
    listlen := 2
    basekeys := 0
    data := { entries := #[] }
    a := { cells := #[], backing := .inline, hasValues := false }
    alloced := 0
    pending :=
      #[{ base := 0, len := 1, power := none },
        { base := 1, len := 1, power := none }]
    key_compare := fun _ _ => false
    mr_current := 0
    mr_e := 0
    mr_mask := 0 }

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Concrete two-run regression: the only allowed index is zero and selecting
it performs no neighboring-length read. -/
theorem forceCollapseIndexTraced_two_run_regression :
    forceCollapseIndexTraced? forceCollapseTwoRegressionState =
      { result := some 0, trace := AccessTrace.empty } := by
  decide

set_option backward.privateInPublic true in
private def forceCollapseEmptyRegressionState : MergeState Nat Nat :=
  { forceCollapseTwoRegressionState with pending := #[] }

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The selector's out-of-loop failure arm is observable on a concrete empty
stack and agrees with `forceCollapseIndex? = none`; the collapse loop itself
short-circuits before calling this arm. -/
theorem forceCollapseIndexTraced_empty_failure_regression :
    forceCollapseIndexTraced? forceCollapseEmptyRegressionState =
      { result := none, trace := AccessTrace.empty } ∧
    forceCollapseIndex? forceCollapseEmptyRegressionState = none := by
  decide

set_option backward.privateInPublic true in
private def forceCollapseLowerRegressionState : MergeState Nat Nat :=
  { min_gallop := MIN_GALLOP
    listlen := 6
    basekeys := 0
    data := { entries := #[] }
    a := { cells := #[], backing := .inline, hasValues := false }
    alloced := 0
    pending :=
      #[{ base := 0, len := 1, power := none },
        { base := 1, len := 2, power := none },
        { base := 3, len := 3, power := none }]
    key_compare := fun _ _ => false
    mr_current := 0
    mr_e := 0
    mr_mask := 0 }

set_option backward.privateInPublic true in
private def forceCollapseTieRegressionState : MergeState Nat Nat :=
  { forceCollapseLowerRegressionState with
    pending :=
      #[{ base := 0, len := 1, power := none },
        { base := 1, len := 2, power := none },
        { base := 3, len := 1, power := none }] }

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Concrete strict signed-comparison regression: the lower pair is selected
after the two neighboring records are read in the sequential Lean model's
order. -/
theorem forceCollapseIndexTraced_lower_branch_regression :
    forceCollapseIndexTraced? forceCollapseLowerRegressionState =
      { result := some 0
        trace :=
          { accesses :=
              [{ kind := .read, region := .pendingRuns, index := 0, extent := 3 },
               { kind := .read, region := .pendingRuns, index := 2, extent := 3 }]
            pushDepths := []
            fuelExhausted := false } } := by
  decide

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Concrete equality regression: the strict comparison is false on a tie, so
the top pair is selected after the same ordered reads. -/
theorem forceCollapseIndexTraced_tie_chooses_top_regression :
    forceCollapseIndexTraced? forceCollapseTieRegressionState =
      { result := some 1
        trace :=
          { accesses :=
              [{ kind := .read, region := .pendingRuns, index := 0, extent := 3 },
               { kind := .read, region := .pendingRuns, index := 2, extent := 3 }]
            pushDepths := []
            fuelExhausted := false } } := by
  decide

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The synthetic zero-fuel failure is observably reachable on a concrete
three-run state. -/
theorem mergeForceCollapseLoopTraced_zero_fuel_regression :
    (mergeForceCollapseLoopTraced? 0 forceCollapseTieRegressionState).result.map
        (fun result => (result.returnCode, result.fuelExhausted)) =
      some (-1, true) ∧
    (mergeForceCollapseLoopTraced? 0
      forceCollapseTieRegressionState).trace.fuelExhausted = true ∧
    (mergeForceCollapseLoopTraced? 0
      forceCollapseTieRegressionState).erase =
      mergeForceCollapseLoop? 0 forceCollapseTieRegressionState := by
  constructor
  · decide
  constructor
  · decide
  · exact erase_mergeForceCollapseLoopTraced_zero _

set_option backward.privateInPublic true in
private def forceCollapseRejectedMergeState : MergeState Nat Nat :=
  { forceCollapseTieRegressionState with
    listlen := 0
    pending :=
      #[{ base := 0, len := 0, power := none },
        { base := 0, len := 0, power := none }] }

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Concrete delegated-failure regression: selection succeeds, `merge_at`
records both pending reads, and its nonpositive-run guard rejects the call.
The failure retains those events and does not masquerade as fuel exhaustion. -/
theorem mergeForceCollapseLoopTraced_delegated_failure_regression :
    (mergeForceCollapseLoopTraced? 1
      forceCollapseRejectedMergeState).result = none ∧
    (mergeForceCollapseLoopTraced? 1
      forceCollapseRejectedMergeState).trace.accesses =
      [{ kind := .read, region := .pendingRuns, index := 0, extent := 2 },
       { kind := .read, region := .pendingRuns, index := 1, extent := 2 }] ∧
    (mergeForceCollapseLoopTraced? 1
      forceCollapseRejectedMergeState).trace.fuelExhausted = false := by
  decide

end CPythonListsort
