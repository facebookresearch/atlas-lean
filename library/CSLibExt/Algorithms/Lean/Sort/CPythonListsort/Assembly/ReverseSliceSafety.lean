/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.SortSliceSafety
public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.ReverseSlice

@[expose] public section

/-!
# Slice-reversal safety

This module instruments the two physical phases of CPython's
`sortslice_reverse`.  A key phase is always executed; a synchronized-values
phase is executed from the same pre-state exactly when the explicit values
mode is enabled.  Each phase performs the reviewed reversal itself through
typed access wrappers, so the trace is produced by execution rather than
attached to an independently computed result.
-/

namespace CPythonListsort

universe u v

variable {κ : Type u} {ν : Type v}

/-- Which physical `reverse_slice` call is being instrumented. -/
inductive ReverseSlicePhase where
  | keys
  | values
  deriving DecidableEq, Repr

namespace ReverseSlicePhase

def readTraced? (phase : ReverseSlicePhase) (slice : SortSlice κ ν)
    (index : Int) : TraceResult (SortSliceEntry κ ν) :=
  match phase with
  | .keys => TraceResult.sortSliceKeysRead? slice index
  | .values => TraceResult.sortSliceValuesRead? slice index

def writeTraced? (phase : ReverseSlicePhase) (slice : SortSlice κ ν)
    (index : Int) (entry : SortSliceEntry κ ν) : TraceResult (SortSlice κ ν) :=
  match phase with
  | .keys => TraceResult.sortSliceKeysWrite? slice index entry
  | .values => TraceResult.sortSliceValuesWrite? slice index entry

@[simp]
theorem erase_readTraced (phase : ReverseSlicePhase)
    (slice : SortSlice κ ν) (index : Int) :
    (phase.readTraced? slice index).erase = slice.read? index := by
  cases phase <;> rfl

@[simp]
theorem erase_writeTraced (phase : ReverseSlicePhase)
    (slice : SortSlice κ ν) (index : Int) (entry : SortSliceEntry κ ν) :
    (phase.writeTraced? slice index entry).erase = slice.write? index entry := by
  cases phase <;> rfl

end ReverseSlicePhase

set_option backward.privateInPublic true in
private def reverseSliceResult (slice : SortSlice κ ν)
    (fuelExhausted : Bool) : ReverseSliceResult κ ν :=
  { slice := slice, fuelExhausted := fuelExhausted }

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- One genuinely instrumented physical `reverse_slice` loop. -/
def reverseSlicePhaseLoopTraced? :
    Nat → ReverseSlicePhase → SortSlice κ ν → Int → Int →
      TraceResult (ReverseSliceResult κ ν)
  | 0, _, slice, lo, hi =>
      let result := reverseSliceResult slice (decide (lo < hi))
      if lo < hi then
        (TraceResult.pure result).markFuelExhausted
      else
        TraceResult.pure result
  | fuel + 1, phase, slice, lo, hi =>
      if lo < hi then
        (phase.readTraced? slice lo).bind fun left =>
          (phase.readTraced? slice hi).bind fun right =>
            (phase.writeTraced? slice lo right).bind fun afterLeft =>
              (phase.writeTraced? afterLeft hi left).bind fun afterRight =>
                reverseSlicePhaseLoopTraced? fuel phase afterRight
                  (lo + 1) (hi - 1)
      else
        TraceResult.pure (reverseSliceResult slice false)

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Traced half-open `reverse_slice` for one physical array.

The returned `SortSlice` is the paired-snapshot semantic update for that
physical phase, not a literal intermediate C store.  In particular, callers
that instrument both key and values phases must run each phase from the same
pre-state and compose their traces; they must not feed the key-phase result to
the values phase. -/
def reverseSlicePhaseTraced? (phase : ReverseSlicePhase)
    (slice : SortSlice κ ν) (lo hi : Int) :
    TraceResult (ReverseSliceResult κ ν) :=
  if lo ≤ hi then
    if lo < hi then
      reverseSlicePhaseLoopTraced? (hi - lo).toNat phase slice lo (hi - 1)
    else
      TraceResult.pure (reverseSliceResult slice false)
  else
    TraceResult.failure

/-- Public key-array specialization of the traced `reverse_slice`. -/
def reverseSliceTraced? (slice : SortSlice κ ν) (lo hi : Int) :
    TraceResult (ReverseSliceResult κ ν) :=
  reverseSlicePhaseTraced? .keys slice lo hi

/-- Traced `sortslice_reverse`: complete key reversal first, then the complete
synchronized-values reversal from the same pre-state when values are present.
Both phases execute the paired snapshot update; the second phase's result is
the same reviewed reversal, while its events represent the second C array. -/
def sortsliceReverseTraced? (valuesPresent : Bool)
    (slice : SortSlice κ ν) (base : Int) (n : Nat) :
    TraceResult (ReverseSliceResult κ ν) :=
  let hi := base + Int.ofNat n
  (reverseSlicePhaseTraced? .keys slice base hi).bind fun keyResult =>
    if valuesPresent then
      reverseSlicePhaseTraced? .values slice base hi
    else
      TraceResult.pure keyResult

private theorem reverseSlicePhaseLoopTraced_stopped (fuel : Nat) (phase : ReverseSlicePhase)
    (slice : SortSlice κ ν) (lo hi : Int) (hstop : ¬ lo < hi) :
    reverseSlicePhaseLoopTraced? fuel phase slice lo hi =
      TraceResult.pure (reverseSliceResult slice false) := by
  cases fuel <;> simp [reverseSlicePhaseLoopTraced?, hstop]

private theorem reverseSlicePhaseTraced_eq_loop (phase : ReverseSlicePhase)
    (slice : SortSlice κ ν) (lo hi : Int) (hordered : lo ≤ hi) :
    reverseSlicePhaseTraced? phase slice lo hi =
      reverseSlicePhaseLoopTraced? (hi - lo).toNat phase slice lo (hi - 1) := by
  rw [reverseSlicePhaseTraced?, ite_eq_left hordered]
  split
  · rfl
  · exact (reverseSlicePhaseLoopTraced_stopped _ _ _ _ _ (by omega)).symm

/-! ## Merge-memory event freedom -/

private theorem reverse_bind_events_eq_nil {α β} (current : TraceResult α)
    (next : α → TraceResult β)
    (hcurrent : current.trace.memoryEvents = [] ∧ current.trace.policyEvents = [])
    (hnext : ∀ x, (next x).trace.memoryEvents = [] ∧ (next x).trace.policyEvents = []) :
    (current.bind next).trace.memoryEvents = [] ∧ (current.bind next).trace.policyEvents = [] :=
  ⟨TraceResult.memoryEvents_bind_eq_nil _ _ hcurrent.1 fun x => (hnext x).1,
    TraceResult.policyEvents_bind_eq_nil _ _ hcurrent.2 fun x => (hnext x).2⟩

private theorem reverseSlicePhaseLoopTraced_events_eq_nil
    (fuel : Nat) (phase : ReverseSlicePhase) (slice : SortSlice κ ν)
    (lo hi : Int) :
    (reverseSlicePhaseLoopTraced? fuel phase slice lo hi).trace.memoryEvents = [] ∧
    (reverseSlicePhaseLoopTraced? fuel phase slice lo hi).trace.policyEvents = [] := by
  induction fuel generalizing slice lo hi with
  | zero =>
      rw [reverseSlicePhaseLoopTraced?]
      split <;> exact ⟨rfl, rfl⟩
  | succ fuel ih =>
      rw [reverseSlicePhaseLoopTraced?]
      split
      · refine reverse_bind_events_eq_nil _ _ ?_ fun left =>
          reverse_bind_events_eq_nil _ _ ?_ fun right =>
          reverse_bind_events_eq_nil _ _ ?_ fun afterLeft =>
          reverse_bind_events_eq_nil _ _ ?_ fun afterRight =>
          ih afterRight (lo + 1) (hi - 1)
        all_goals cases phase <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩

private theorem reverseSlicePhaseTraced_events_eq_nil
    (phase : ReverseSlicePhase) (slice : SortSlice κ ν) (lo hi : Int) :
    (reverseSlicePhaseTraced? phase slice lo hi).trace.memoryEvents = [] ∧
    (reverseSlicePhaseTraced? phase slice lo hi).trace.policyEvents = [] := by
  by_cases hordered : lo ≤ hi
  · rw [reverseSlicePhaseTraced_eq_loop phase slice lo hi hordered]
    exact reverseSlicePhaseLoopTraced_events_eq_nil _ _ _ _ _
  · rw [reverseSlicePhaseTraced?, ite_eq_right hordered]
    exact ⟨rfl, rfl⟩

private theorem sortsliceReverseTraced_events_eq_nil
    (valuesPresent : Bool) (slice : SortSlice κ ν) (base : Int) (n : Nat) :
    (sortsliceReverseTraced? valuesPresent slice base n).trace.memoryEvents = [] ∧
    (sortsliceReverseTraced? valuesPresent slice base n).trace.policyEvents = [] := by
  unfold sortsliceReverseTraced?
  apply reverse_bind_events_eq_nil
  · exact reverseSlicePhaseTraced_events_eq_nil _ _ _ _
  · intro keyResult
    cases valuesPresent
    · exact ⟨rfl, rfl⟩
    · exact reverseSlicePhaseTraced_events_eq_nil _ _ _ _

/-- A physical `reverse_slice` phase cannot emit a merge-memory boundary,
including malformed ranges and synthetic fuel-exhaustion paths. -/
theorem reverseSlicePhaseTraced_memoryEvents_eq_nil
    (phase : ReverseSlicePhase) (slice : SortSlice κ ν) (lo hi : Int) :
    (reverseSlicePhaseTraced? phase slice lo hi).trace.memoryEvents = [] := by
  exact (reverseSlicePhaseTraced_events_eq_nil phase slice lo hi).1

/-- The complete key-and-optional-values `sortslice_reverse` wrapper cannot
emit a merge-memory boundary on any success, failure, or fuel path. -/
theorem sortsliceReverseTraced_memoryEvents_eq_nil
    (valuesPresent : Bool) (slice : SortSlice κ ν) (base : Int) (n : Nat) :
    (sortsliceReverseTraced? valuesPresent slice base n).trace.memoryEvents =
      [] := by
  exact (sortsliceReverseTraced_events_eq_nil valuesPresent slice base n).1

/-! ## Logical-policy event freedom -/

/-- A physical reverse phase emits no formed-run or logical-merge event on
any success, failure, or synthetic fuel path. -/
theorem reverseSlicePhaseTraced_policyEvents_eq_nil
    (phase : ReverseSlicePhase) (slice : SortSlice κ ν) (lo hi : Int) :
    (reverseSlicePhaseTraced? phase slice lo hi).trace.policyEvents = [] := by
  exact (reverseSlicePhaseTraced_events_eq_nil phase slice lo hi).2

/-- The complete key-and-optional-values reverse emits no logical policy
event. -/
theorem sortsliceReverseTraced_policyEvents_eq_nil
    (valuesPresent : Bool) (slice : SortSlice κ ν) (base : Int) (n : Nat) :
    (sortsliceReverseTraced? valuesPresent slice base n).trace.policyEvents =
      [] := by
  exact (sortsliceReverseTraced_events_eq_nil valuesPresent slice base n).2

@[simp]
theorem erase_reverseSlicePhaseLoopTraced
    (fuel : Nat) (phase : ReverseSlicePhase) (slice : SortSlice κ ν)
    (lo hi : Int) :
    (reverseSlicePhaseLoopTraced? fuel phase slice lo hi).erase =
      reverseSliceLoop? fuel slice lo hi := by
  induction fuel generalizing slice lo hi with
  | zero =>
      by_cases h : lo < hi <;>
        simp [reverseSlicePhaseLoopTraced?, reverseSliceLoop?, h,
          reverseSliceResult]
  | succ fuel ih =>
      by_cases h : lo < hi
      · cases phase <;>
          simp [reverseSlicePhaseLoopTraced?, reverseSliceLoop?, h,
            TraceResult.erase_bind, ih]
      · simp [reverseSlicePhaseLoopTraced?, reverseSliceLoop?, h,
          reverseSliceResult]

@[simp]
theorem erase_reverseSlicePhaseTraced (phase : ReverseSlicePhase)
    (slice : SortSlice κ ν) (lo hi : Int) :
    (reverseSlicePhaseTraced? phase slice lo hi).erase =
      reverseSlice? slice lo hi := by
  unfold reverseSlicePhaseTraced? reverseSlice?
  by_cases hordered : lo ≤ hi
  · rw [if_pos hordered, if_pos hordered]
    by_cases hactive : lo < hi
    · rw [if_pos hactive, if_pos hactive]
      exact erase_reverseSlicePhaseLoopTraced _ _ _ _ _
    · rw [if_neg hactive, if_neg hactive]
      rfl
  · rw [if_neg hordered, if_neg hordered]
    rfl

@[simp]
theorem erase_reverseSliceTraced (slice : SortSlice κ ν) (lo hi : Int) :
    (reverseSliceTraced? slice lo hi).erase = reverseSlice? slice lo hi := by
  simp [reverseSliceTraced?]

@[simp]
theorem erase_sortsliceReverseTraced (valuesPresent : Bool)
    (slice : SortSlice κ ν) (base : Int) (n : Nat) :
    (sortsliceReverseTraced? valuesPresent slice base n).erase =
      sortsliceReverse? slice base n := by
  cases valuesPresent
  · simp [sortsliceReverseTraced?, sortsliceReverse?, TraceResult.erase_bind]
  · unfold sortsliceReverseTraced? sortsliceReverse?
    rw [TraceResult.erase_bind, erase_reverseSlicePhaseTraced]
    cases hresult : reverseSlice? slice base (base + Int.ofNat n) with
    | none => rfl
    | some result =>
        simp only [Option.bind_some, if_true, erase_reverseSlicePhaseTraced]
        exact hresult

private structure ReverseTraceSafe {α} (execution : TraceResult α) : Prop where
  fuel : execution.trace.fuelExhausted = false
  noPushes : execution.trace.pushDepths = []
  bounds : execution.trace.allAccessesInBounds
  tempLive : execution.trace.tempPayloadAccessesLive

namespace ReverseTraceSafe

private theorem pure {α} (value : α) :
    ReverseTraceSafe (TraceResult.pure value) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact AccessTrace.allAccessesInBounds_empty
  · exact AccessTrace.tempPayloadAccessesLive_empty

private theorem bind {α β} (current : TraceResult α) (next : α → TraceResult β)
    (value : α) (hresult : current.result = some value)
    (hcurrent : ReverseTraceSafe current)
    (hnext : ReverseTraceSafe (next value)) :
    ReverseTraceSafe (current.bind next) := by
  constructor
  · simp [TraceResult.trace_bind, hresult, hcurrent.fuel, hnext.fuel]
  · simp [TraceResult.trace_bind, hresult, AccessTrace.compose,
      hcurrent.noPushes, hnext.noPushes]
  · rw [TraceResult.trace_bind, hresult,
      AccessTrace.allAccessesInBounds_compose]
    exact ⟨hcurrent.bounds, hnext.bounds⟩
  · rw [TraceResult.trace_bind, hresult,
      AccessTrace.tempPayloadAccessesLive_compose]
    exact ⟨hcurrent.tempLive, hnext.tempLive⟩

private theorem captureAccess {α} {kind : AccessKind} {region : AccessRegion}
    {index : Int} {extent : Nat} {result : Option α}
    (hindex : 0 ≤ index ∧ index < Int.ofNat extent)
    (hlive : (AccessEvent.mk kind region index extent).TempPayloadLive) :
    ReverseTraceSafe (TraceResult.captureAccess kind region index extent result) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simpa [TraceResult.captureAccess, AccessTrace.singletonAccess,
      AccessTrace.allAccessesInBounds, AccessEvent.InBounds] using hindex
  · simpa [TraceResult.captureAccess, AccessTrace.singletonAccess,
      AccessTrace.tempPayloadAccessesLive] using hlive

end ReverseTraceSafe

private theorem reversePhaseRead_safe (phase : ReverseSlicePhase)
    {slice : SortSlice κ ν} {index : Int} {valuesPresent : Bool}
    (hindex : SortSlice.IndexInBounds slice index)
    (hMode : SortSlice.ValuesModeInvariant valuesPresent slice) :
    ∃ entry, (phase.readTraced? slice index).result = some entry ∧
      SortSlice.EntryMatchesValuesMode valuesPresent entry ∧
      ReverseTraceSafe (phase.readTraced? slice index) := by
  obtain ⟨entry, hread⟩ := SortSlice.read_eq_some_of_indexInBounds slice index hindex
  refine ⟨entry, (phase.erase_readTraced slice index).trans hread,
    hMode.read_matches_of_eq_some hread, ?_⟩
  cases phase <;> exact ReverseTraceSafe.captureAccess hindex True.intro

private theorem reversePhaseWrite_safe (phase : ReverseSlicePhase)
    {slice : SortSlice κ ν} {index : Int} {valuesPresent : Bool} {entry : SortSliceEntry κ ν}
    (hindex : SortSlice.IndexInBounds slice index)
    (hMode : SortSlice.ValuesModeInvariant valuesPresent slice)
    (hentry : SortSlice.EntryMatchesValuesMode valuesPresent entry) :
    ∃ updated, (phase.writeTraced? slice index entry).result = some updated ∧
      updated.entries.size = slice.entries.size ∧
      SortSlice.ValuesModeInvariant valuesPresent updated ∧
      ReverseTraceSafe (phase.writeTraced? slice index entry) := by
  obtain ⟨updated, hwrite⟩ := SortSlice.write_eq_some_of_indexInBounds slice index entry hindex
  refine ⟨updated, (phase.erase_writeTraced slice index entry).trans hwrite,
    SortSlice.write_entries_size_of_eq_some _ _ _ _ hwrite,
    hMode.write_preserved_of_eq_some hentry hwrite, ?_⟩
  cases phase <;> exact ReverseTraceSafe.captureAccess hindex True.intro

private structure ReversePhaseLoopSafetyPost
    (fuel : Nat) (phase : ReverseSlicePhase) (before : SortSlice κ ν)
    (lo hi : Int) (valuesPresent : Bool)
    (result : ReverseSliceResult κ ν) : Prop where
  resultEq :
    (reverseSlicePhaseLoopTraced? fuel phase before lo hi).result = some result
  resultFuel : result.fuelExhausted = false
  traceSafe : ReverseTraceSafe
    (reverseSlicePhaseLoopTraced? fuel phase before lo hi)
  exactErasure :
    (reverseSlicePhaseLoopTraced? fuel phase before lo hi).erase =
      reverseSliceLoop? fuel before lo hi
  valuesMode : SortSlice.ValuesModeInvariant valuesPresent result.slice
  sizeEq : result.slice.entries.size = before.entries.size

private theorem reverseSlicePhaseLoopTraced_safe
    (fuel : Nat) (phase : ReverseSlicePhase) (slice : SortSlice κ ν)
    (lo hi : Int) (valuesPresent : Bool)
    (hlo : 0 ≤ lo)
    (hhi : hi < Int.ofNat slice.entries.size)
    (hspan : hi - lo ≤ Int.ofNat fuel)
    (hMode : SortSlice.ValuesModeInvariant valuesPresent slice) :
    ∃ result,
      ReversePhaseLoopSafetyPost fuel phase slice lo hi valuesPresent result := by
  have stopped {fuel : Nat} {slice : SortSlice κ ν} {lo hi : Int}
      (hstop : ¬ lo < hi) (hMode : SortSlice.ValuesModeInvariant valuesPresent slice) :
      ∃ result, ReversePhaseLoopSafetyPost fuel phase slice lo hi valuesPresent result := by
    have heq := reverseSlicePhaseLoopTraced_stopped fuel phase slice lo hi hstop
    refine ⟨reverseSliceResult slice false, ?_, rfl, ?_,
      erase_reverseSlicePhaseLoopTraced _ _ _ _ _, hMode, rfl⟩
    · rw [heq]
      rfl
    · rw [heq]
      exact ReverseTraceSafe.pure _
  induction fuel generalizing slice lo hi with
  | zero =>
      change hi - lo ≤ 0 at hspan
      exact stopped (by omega) hMode
  | succ fuel ih =>
      by_cases hactive : lo < hi
      · have hloIndex : SortSlice.IndexInBounds slice lo := by
          exact ⟨hlo, lt_trans hactive hhi⟩
        have hhiIndex : SortSlice.IndexInBounds slice hi := by
          exact ⟨by omega, hhi⟩
        obtain ⟨left, hleft, hleftMatches, hreadLeftSafe⟩ :=
          reversePhaseRead_safe phase hloIndex hMode
        obtain ⟨right, hright, hrightMatches, hreadRightSafe⟩ :=
          reversePhaseRead_safe phase hhiIndex hMode
        obtain ⟨afterLeft, hafterLeft, hafterLeftSize, hafterLeftMode, hwriteLeftSafe⟩ :=
          reversePhaseWrite_safe phase hloIndex hMode hrightMatches
        obtain ⟨afterRight, hafterRight, hafterRightSize, hafterRightMode, hwriteRightSafe⟩ :=
          reversePhaseWrite_safe phase (hhiIndex.of_size_eq hafterLeftSize)
            hafterLeftMode hleftMatches
        have hnextLo : 0 ≤ lo + 1 := by omega
        have hnextHi : hi - 1 < Int.ofNat afterRight.entries.size := by
          rw [hafterRightSize, hafterLeftSize]
          omega
        have hnextSpan :
            hi - 1 - (lo + 1) ≤ Int.ofNat fuel := by
          simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one] at hspan ⊢
          omega
        rcases ih afterRight (lo + 1) (hi - 1)
            hnextLo hnextHi hnextSpan hafterRightMode with ⟨result, hrest⟩
        refine ⟨result, ?_, hrest.resultFuel, ?_, erase_reverseSlicePhaseLoopTraced _ _ _ _ _,
          hrest.valuesMode, hrest.sizeEq.trans (hafterRightSize.trans hafterLeftSize)⟩
        · simp [reverseSlicePhaseLoopTraced?, hactive, TraceResult.bind, hleft, hright,
            hafterLeft, hafterRight, hrest.resultEq]
        · rw [reverseSlicePhaseLoopTraced?, ite_eq_left hactive]
          apply ReverseTraceSafe.bind _ _ left hleft hreadLeftSafe
          apply ReverseTraceSafe.bind _ _ right hright hreadRightSafe
          apply ReverseTraceSafe.bind _ _ afterLeft hafterLeft hwriteLeftSafe
          apply ReverseTraceSafe.bind _ _ afterRight hafterRight hwriteRightSafe
          exact hrest.traceSafe
      · exact stopped hactive hMode

/-- Safety result for one physical half-open reversal. -/
structure ReverseSlicePhaseSafetyPost
    (phase : ReverseSlicePhase) (before : SortSlice κ ν) (lo hi : Int)
    (valuesPresent : Bool) (result : ReverseSliceResult κ ν) : Prop where
  resultEq :
    (reverseSlicePhaseTraced? phase before lo hi).result = some result
  resultFuel : result.fuelExhausted = false
  traceFuel :
    (reverseSlicePhaseTraced? phase before lo hi).trace.fuelExhausted = false
  accessesInBounds :
    (reverseSlicePhaseTraced? phase before lo hi).trace.allAccessesInBounds
  tempAccessesLive :
    (reverseSlicePhaseTraced? phase before lo hi).trace.tempPayloadAccessesLive
  noPushes :
    (reverseSlicePhaseTraced? phase before lo hi).trace.pushDepths = []
  exactErasure :
    (reverseSlicePhaseTraced? phase before lo hi).erase =
      reverseSlice? before lo hi
  valuesMode : SortSlice.ValuesModeInvariant valuesPresent result.slice
  sizeEq : result.slice.entries.size = before.entries.size

/-- Every physical `reverse_slice` phase with `0 ≤ lo ≤ hi ≤ slice.entries.size`
terminates without exhausting its distance fuel, preserves extent and values
mode, and records only in-bounds ordinary accesses (dropping the phase/mode
validity restriction is derived here). -/
theorem reverseSlicePhaseTraced_safe (phase : ReverseSlicePhase)
    (slice : SortSlice κ ν) (lo hi : Int) (valuesPresent : Bool)
    (hlo : 0 ≤ lo) (hhi : hi ≤ Int.ofNat slice.entries.size)
    (hordered : lo ≤ hi)
    (hMode : SortSlice.ValuesModeInvariant valuesPresent slice) :
    ∃ result,
      ReverseSlicePhaseSafetyPost phase slice lo hi valuesPresent result := by
  have hspan : hi - 1 - lo ≤ Int.ofNat (hi - lo).toNat := by
    rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hordered)]
    omega
  obtain ⟨result, hloop⟩ := reverseSlicePhaseLoopTraced_safe (hi - lo).toNat phase slice lo
    (hi - 1) valuesPresent hlo (by omega) hspan hMode
  have heq := hloop.resultEq
  have hsafe := hloop.traceSafe
  rw [← reverseSlicePhaseTraced_eq_loop phase slice lo hi hordered] at heq hsafe
  exact ⟨result, heq, hloop.resultFuel, hsafe.fuel, hsafe.bounds, hsafe.tempLive, hsafe.noPushes,
    erase_reverseSlicePhaseTraced _ _ _ _, hloop.valuesMode, hloop.sizeEq⟩

private theorem ReverseSlicePhaseSafetyPost.traceSafe {phase : ReverseSlicePhase}
    {slice : SortSlice κ ν} {lo hi : Int} {valuesPresent : Bool} {result : ReverseSliceResult κ ν}
    (h : ReverseSlicePhaseSafetyPost phase slice lo hi valuesPresent result) :
    ReverseTraceSafe (reverseSlicePhaseTraced? phase slice lo hi) :=
  ⟨h.traceFuel, h.noPushes, h.accessesInBounds, h.tempAccessesLive⟩

/-- Public safety certificate for the complete synchronized reversal. -/
structure ReverseSliceSafetyPost
    (before : SortSlice κ ν) (valuesPresent : Bool) (base : Int) (n : Nat)
    (result : ReverseSliceResult κ ν) : Prop where
  resultEq :
    (sortsliceReverseTraced? valuesPresent before base n).result = some result
  resultFuel : result.fuelExhausted = false
  traceFuel :
    (sortsliceReverseTraced? valuesPresent before base n).trace.fuelExhausted =
      false
  accessesInBounds :
    (sortsliceReverseTraced? valuesPresent before base n).trace.allAccessesInBounds
  tempAccessesLive :
    (sortsliceReverseTraced? valuesPresent before base n).trace.tempPayloadAccessesLive
  noPushes :
    (sortsliceReverseTraced? valuesPresent before base n).trace.pushDepths = []
  exactErasure :
    (sortsliceReverseTraced? valuesPresent before base n).erase =
      sortsliceReverse? before base n
  valuesMode : SortSlice.ValuesModeInvariant valuesPresent result.slice
  sizeEq : result.slice.entries.size = before.entries.size

/-- `sortslice_reverse` is adequate and safe on every valid half-open range.
The optional second physical phase is controlled by the explicit C-pointer
mode, never inferred from an individual entry.

The `n = 0` case is an intentional totalization of the Lean model: CPython's
body decrements its exclusive high pointer before testing it, while every
reviewed C call site supplies a positive length.  Consequently the empty-range
case proved here is a model-domain extension, not a claim about executing the C
body on a zero-length range. -/
theorem sortsliceReverse_safe (valuesPresent : Bool) (slice : SortSlice κ ν)
    (base : Int) (n : Nat)
    (hrange : SortSlice.RangeInBounds slice base n)
    (hMode : SortSlice.ValuesModeInvariant valuesPresent slice) :
    ∃ result, ReverseSliceSafetyPost slice valuesPresent base n result := by
  let hi := base + Int.ofNat n
  have hlo : 0 ≤ base := hrange.1
  have hhi : hi ≤ Int.ofNat slice.entries.size := hrange.2
  have hordered : base ≤ hi := by
    dsimp [hi]
    exact le_add_of_nonneg_right (Int.natCast_nonneg n)
  rcases reverseSlicePhaseTraced_safe .keys slice base hi valuesPresent hlo hhi
      hordered hMode with ⟨keyResult, hkeys⟩
  have hfullSafe : ReverseTraceSafe (sortsliceReverseTraced? valuesPresent slice base n) := by
    unfold sortsliceReverseTraced?
    apply ReverseTraceSafe.bind _ _ keyResult hkeys.resultEq hkeys.traceSafe
    split
    · obtain ⟨_, hvalues⟩ := reverseSlicePhaseTraced_safe .values slice base hi valuesPresent
        hlo hhi hordered hMode
      exact hvalues.traceSafe
    · exact ReverseTraceSafe.pure keyResult
  -- Both physical phases erase to the same reversal of the original slice.
  have herase := erase_sortsliceReverseTraced valuesPresent slice base n
  have hresult := herase.trans (hkeys.exactErasure.symm.trans hkeys.resultEq)
  exact ⟨keyResult, hresult, hkeys.resultFuel, hfullSafe.fuel, hfullSafe.bounds,
    hfullSafe.tempLive, hfullSafe.noPushes, herase, hkeys.valuesMode, hkeys.sizeEq⟩

/-! ## Exact event-order pins -/

/-- One active swap records the left read, right read, left write, right write,
and only then the recursive tail. -/
theorem reverseSlicePhaseLoopTraced_swap_trace_order
    (fuel : Nat) (phase : ReverseSlicePhase) (slice : SortSlice κ ν)
    (lo hi : Int) (left right : SortSliceEntry κ ν)
    (afterLeft afterRight : SortSlice κ ν)
    (hactive : lo < hi)
    (hleft : (phase.readTraced? slice lo).result = some left)
    (hright : (phase.readTraced? slice hi).result = some right)
    (hafterLeft :
      (phase.writeTraced? slice lo right).result = some afterLeft)
    (hafterRight :
      (phase.writeTraced? afterLeft hi left).result = some afterRight) :
    (reverseSlicePhaseLoopTraced? (fuel + 1) phase slice lo hi).trace =
      (phase.readTraced? slice lo).trace.compose
        ((phase.readTraced? slice hi).trace.compose
          ((phase.writeTraced? slice lo right).trace.compose
            ((phase.writeTraced? afterLeft hi left).trace.compose
              (reverseSlicePhaseLoopTraced? fuel phase afterRight
                (lo + 1) (hi - 1)).trace))) := by
  simp [reverseSlicePhaseLoopTraced?, hactive, TraceResult.trace_bind,
    hleft, hright, hafterLeft, hafterRight]

/-- In values mode the complete key-array reversal trace precedes the complete
synchronized-values reversal trace. -/
theorem sortsliceReverseTraced_values_trace_order
    (slice : SortSlice κ ν) (base : Int) (n : Nat)
    (keyResult : ReverseSliceResult κ ν)
    (hkey :
      (reverseSlicePhaseTraced? .keys slice base
        (base + Int.ofNat n)).result = some keyResult) :
    (sortsliceReverseTraced? true slice base n).trace =
      (reverseSlicePhaseTraced? .keys slice base
        (base + Int.ofNat n)).trace.compose
      (reverseSlicePhaseTraced? .values slice base
        (base + Int.ofNat n)).trace := by
  rw [sortsliceReverseTraced?, TraceResult.trace_bind, hkey]
  rfl

/-- With no synchronized-values storage, the C pointer guard suppresses the
second physical phase: the complete trace is exactly the key-phase trace. -/
theorem sortsliceReverseTraced_no_values_trace_order
    (slice : SortSlice κ ν) (base : Int) (n : Nat) :
    (sortsliceReverseTraced? false slice base n).trace =
      (reverseSlicePhaseTraced? .keys slice base
        (base + Int.ofNat n)).trace := by
  unfold sortsliceReverseTraced?
  rw [TraceResult.trace_bind]
  cases (reverseSlicePhaseTraced? .keys slice base
    (base + Int.ofNat n)).result <;>
      simp [TraceResult.pure, AccessTrace.compose_empty_right]

/-! ## Branch and failure anti-vacuity regressions -/

set_option backward.privateInPublic true in
private def reverseRegressionSlice : SortSlice Nat Nat :=
  { entries :=
      #[{ key := 0, value := some 10 },
        { key := 1, value := some 11 },
        { key := 2, value := some 12 },
        { key := 3, value := some 13 }] }

set_option backward.privateInPublic true in
private def reverseNoValuesRegressionSlice : SortSlice Nat Nat :=
  { entries :=
      #[{ key := 0, value := none },
        { key := 1, value := none },
        { key := 2, value := none },
        { key := 3, value := none }] }

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- An empty range succeeds without an access or fuel marker.  This is the
Lean model's deliberate totalization, not a reachable call of the C body. -/
theorem sortsliceReverseTraced_empty_regression :
    (sortsliceReverseTraced? true reverseRegressionSlice 2 0).result.map
        (fun result => (result.fuelExhausted, result.slice.entries.toList)) =
      some (false, reverseRegressionSlice.entries.toList) ∧
    (sortsliceReverseTraced? true reverseRegressionSlice 2 0).trace =
      AccessTrace.empty := by
  decide

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The totalized empty range is also safe at the one-past endpoint admitted
by `RangeInBounds`; no attempted dereference is fabricated. -/
theorem sortsliceReverseTraced_empty_one_past_regression :
    (sortsliceReverseTraced? true reverseRegressionSlice 4 0).result.map
        (fun result => (result.fuelExhausted, result.slice.entries.toList)) =
      some (false, reverseRegressionSlice.entries.toList) ∧
    (sortsliceReverseTraced? true reverseRegressionSlice 4 0).trace =
      AccessTrace.empty := by
  decide

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- A singleton range also performs no access. -/
theorem sortsliceReverseTraced_singleton_regression :
    (sortsliceReverseTraced? true reverseRegressionSlice 1 1).result.map
        (fun result => (result.fuelExhausted, result.slice.entries.toList)) =
      some (false, reverseRegressionSlice.entries.toList) ∧
    (sortsliceReverseTraced? true reverseRegressionSlice 1 1).trace =
      AccessTrace.empty := by
  decide

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- An odd reversal swaps only its endpoints; the center cell is unchanged and
never appears in either physical phase's access trace. -/
theorem sortsliceReverseTraced_odd_center_regression :
    (sortsliceReverseTraced? true reverseRegressionSlice 0 3).result.map
        (fun result => (result.fuelExhausted, result.slice.entries.toList)) =
      some
        (false,
          [{ key := 2, value := some 12 },
           { key := 1, value := some 11 },
           { key := 0, value := some 10 },
           { key := 3, value := some 13 }]) ∧
    (sortsliceReverseTraced? true reverseRegressionSlice 0 3).trace.accesses.map
        (fun event => (event.kind, event.region, event.index)) =
      [(.read, .inputKeys, 0), (.read, .inputKeys, 2),
       (.write, .inputKeys, 0), (.write, .inputKeys, 2),
       (.read, .synchronizedValues, 0), (.read, .synchronizedValues, 2),
       (.write, .synchronizedValues, 0), (.write, .synchronizedValues, 2)] := by
  decide

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- A concrete no-values execution reverses the paired snapshot while emitting
only key-array events, pinning the source's `if (values != NULL)` guard. -/
theorem sortsliceReverseTraced_no_values_regression :
    (sortsliceReverseTraced? false reverseNoValuesRegressionSlice 0 4).result.map
        (fun result => (result.fuelExhausted, result.slice.entries.toList)) =
      some
        (false,
          [{ key := 3, value := none },
           { key := 2, value := none },
           { key := 1, value := none },
           { key := 0, value := none }]) ∧
    (sortsliceReverseTraced? false reverseNoValuesRegressionSlice 0 4).trace.accesses.all
        (fun event => event.region = .inputKeys) = true := by
  decide

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- A concrete two-swap values-mode execution reverses the data and records
the complete key phase before the complete synchronized-values phase. -/
theorem sortsliceReverseTraced_two_swap_regression :
    (sortsliceReverseTraced? true reverseRegressionSlice 0 4).result.map
        (fun result => (result.fuelExhausted, result.slice.entries.toList)) =
      some
        (false,
          [{ key := 3, value := some 13 },
           { key := 2, value := some 12 },
           { key := 1, value := some 11 },
           { key := 0, value := some 10 }]) ∧
    (sortsliceReverseTraced? true reverseRegressionSlice 0 4).trace.accesses.map
        (fun event => (event.kind, event.region, event.index)) =
      [(.read, .inputKeys, 0), (.read, .inputKeys, 3),
       (.write, .inputKeys, 0), (.write, .inputKeys, 3),
       (.read, .inputKeys, 1), (.read, .inputKeys, 2),
       (.write, .inputKeys, 1), (.write, .inputKeys, 2),
       (.read, .synchronizedValues, 0), (.read, .synchronizedValues, 3),
       (.write, .synchronizedValues, 0), (.write, .synchronizedValues, 3),
       (.read, .synchronizedValues, 1), (.read, .synchronizedValues, 2),
       (.write, .synchronizedValues, 1), (.write, .synchronizedValues, 2)] := by
  decide

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The otherwise unreachable zero-fuel active arm returns the raw exhausted
result and also marks exhaustion in the trace. -/
theorem reverseSlicePhaseLoopTraced_zero_fuel_regression :
    (reverseSlicePhaseLoopTraced? 0 .keys reverseRegressionSlice 0 1).result.map
        (fun result => result.fuelExhausted) = some true ∧
    (reverseSlicePhaseLoopTraced? 0 .keys reverseRegressionSlice 0 1).trace.fuelExhausted =
      true := by
  decide

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- A reversed half-open interval is rejected before any access. -/
theorem reverseSliceTraced_reversed_range_failure_regression :
    (reverseSliceTraced? reverseRegressionSlice 3 2).result = none ∧
    (reverseSliceTraced? reverseRegressionSlice 3 2).trace = AccessTrace.empty := by
  decide

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- A past-the-end endpoint remains observable: the valid left read precedes
the rejected right read, whose recorded extent is the actual backing size. -/
theorem reverseSliceTraced_oob_failure_regression :
    (reverseSliceTraced? reverseRegressionSlice 0 5).result = none ∧
    (reverseSliceTraced? reverseRegressionSlice 0 5).trace.accesses =
      [{ kind := .read, region := .inputKeys, index := 0, extent := 4 },
       { kind := .read, region := .inputKeys, index := 4, extent := 4 }] ∧
    ¬(reverseSliceTraced? reverseRegressionSlice 0 5).trace.allAccessesInBounds := by
  decide

end CPythonListsort
