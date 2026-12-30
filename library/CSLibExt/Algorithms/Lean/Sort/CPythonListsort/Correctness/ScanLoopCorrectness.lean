/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.MergeForceCollapseCorrectness
public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ScanStepCorrectness

@[expose] public section

/-!
# Correctness of the complete scan and final collapse

This module closes the induction left deliberately open by
`listSortScan_step_correct`.  It follows the actual `listSortScan?` recursion,
uses strict progress to show that the supplied fuel reaches the terminal arm,
and applies `mergeForceCollapse_correct` to the real terminal state.  The
public post retains that pre-finish collapse result, passes an arbitrary
`reverse` flag to the actual cleanup call, and records the successful scan
result.  A separate corollary exposes the simpler forward cleanup state.
-/

namespace CPythonListsort

universe u v

variable {alpha : Type u} {nu : Type v}

/-- Complete correctness certificate for a `listSortScan?` execution.

`terminal` is the state at the real `remaining = 0` call, `collapsed` is the
result returned by the real `mergeForceCollapse?` invocation there, and
`result` is the state after the requested final-reverse/cleanup phase. Retaining
all three keeps the pre-finish sorted/stable run available even though final
reversal changes its order and cleanup may release temporary storage. -/
structure ListSortScanCollapseCorrectnessPost
    (lt : BoolComparator alpha) (source : SortSlice alpha nu)
    (hasKeyfunc : Bool) (inputSize fuel : Nat)
    (state : MergeState (Occurrence alpha) nu)
    (lo scanned remaining : Nat) (reverse : Bool)
    (terminal : MergeState (Occurrence alpha) nu)
    (collapsed : MergeForceCollapseResult (Occurrence alpha) nu)
    (result : ListSortImplResult (Occurrence alpha) nu) : Prop where
  terminalInvariant : ListSortScanCorrectnessInvariant lt source hasKeyfunc
    inputSize terminal inputSize inputSize 0
  collapseCorrectness : MergeForceCollapseCorrectnessPost lt
    (source.entries.map SortSliceEntry.key) source terminal inputSize collapsed
  collapseResultEq : mergeForceCollapse? terminal = some collapsed
  preFinishEquation :
    listSortScan? fuel state lo remaining reverse inputSize =
      finishListSort? collapsed.state reverse inputSize 0 false
  resultEq :
    listSortScan? fuel state lo remaining reverse inputSize = some result
  finishResultEq :
    finishListSort? collapsed.state reverse inputSize 0 false = some result
  returnCode : result.returnCode = 0
  resultFuel : result.fuelExhausted = false
  finalRun :
    ∃ run,
      collapsed.state.pending.toList = [run] ∧
      run.base = terminal.basekeys ∧
      run.endIndex = terminal.basekeys + inputSize ∧
      Sorted (occurrenceComparator lt)
        (pendingRunOccurrenceKeys collapsed.state run) ∧
      StableOccurrencePermutation lt
        (canonicalOccurrenceSegment
          (source.entries.map SortSliceEntry.key) terminal.basekeys inputSize)
        (pendingRunOccurrenceKeys collapsed.state run).toList
  collapsedSnapshot : EntrySnapshotPermutation source collapsed.state.data

namespace ListSortScanCollapseCorrectnessPost

/-- The terminal singleton run is the complete collapsed data array.  This
derived consumer lemma packages the full-array sortedness and stability needed
by both forward and reverse top-level correctness; it adds no field to the
approved scan/collapse post. -/
theorem wholeDataCorrect
    {lt : BoolComparator alpha} {source : SortSlice alpha nu}
    {hasKeyfunc : Bool} {inputSize fuel : Nat}
    {state : MergeState (Occurrence alpha) nu}
    {lo scanned remaining : Nat} {reverse : Bool}
    {terminal : MergeState (Occurrence alpha) nu}
    {collapsed : MergeForceCollapseResult (Occurrence alpha) nu}
    {result : ListSortImplResult (Occurrence alpha) nu}
    (h : ListSortScanCollapseCorrectnessPost lt source hasKeyfunc inputSize fuel
      state lo scanned remaining reverse terminal collapsed result) :
    Sorted (occurrenceComparator lt)
        (collapsed.state.data.entries.map SortSliceEntry.key) ∧
      StableOccurrencePermutation lt
        (tagOccurrences (source.entries.map SortSliceEntry.key)).toList
        (collapsed.state.data.entries.map SortSliceEntry.key).toList := by
  rcases h.finalRun with ⟨run, _, hbase, hend, hcorrect⟩
  have hcollapsedSize : collapsed.state.data.entries.size = inputSize :=
    h.collapseCorrectness.safety.stableFrame.dataSize.trans
      h.terminalInvariant.safety.dataExtent
  have htagSize :
      (tagOccurrences (source.entries.map SortSliceEntry.key)).size = inputSize := by
    simpa [tagOccurrences, tagSortSliceOccurrences, hcollapsedSize] using
      h.collapsedSnapshot.length_eq.symm
  simpa only [pendingRunOccurrenceKeys, canonicalOccurrenceSegment, hbase, hend,
    h.terminalInvariant.safety.basekeys, Nat.zero_add,
    Array.extract_eq_self_of_le hcollapsedSize.le, Array.extract_eq_self_of_le htagSize.le]
    using hcorrect

end ListSortScanCollapseCorrectnessPost

/-- A validated occurrence-tagged input establishes the complete correctness
invariant at the first scan call.  This is an assembly lemma local to the new
whole-scan layer; it does not strengthen the approved one-step contract. -/
theorem listSortScanCorrectnessInvariant_initial
    (lt : BoolComparator alpha) (input : ListSortInput alpha nu)
    (hLower : 2 ≤ input.slice.entries.size)
    (hMax : input.slice.entries.size ≤ PY_LIST_MAX) :
    ListSortScanCorrectnessInvariant lt input.slice input.hasKeyfunc
      input.slice.entries.size
      (initialMergeState (occurrenceComparator lt) input.hasKeyfunc
        input.withOccurrenceKeys.slice).1
      0 0 input.slice.entries.size := by
  let tagged := input.withOccurrenceKeys
  let state :=
    (initialMergeState (occurrenceComparator lt) input.hasKeyfunc tagged.slice).1
  have hTaggedSize : tagged.slice.entries.size = input.slice.entries.size := by
    simp [tagged, ListSortInput.withOccurrenceKeys]
  have hTaggedMax : tagged.slice.entries.size ≤ PY_LIST_MAX := by
    simpa [hTaggedSize] using hMax
  have hPackage := initialMergeState_package (occurrenceComparator lt)
    input.hasKeyfunc tagged.slice hTaggedMax tagged.valuesMode
  have hListlen : state.listlen.toNat = input.slice.entries.size :=
    hPackage.listlenRoundtrip.trans hTaggedSize
  have hSafety : ListSortScanInvariant (occurrenceComparator lt)
      input.hasKeyfunc input.slice.entries.size state 0 0
      input.slice.entries.size := by
    refine
      { hPackage with
        inputSizeLower := hLower
        inputSizeMax := hMax
        listlen := hListlen
        dataExtent := hTaggedSize
        cursor := by simp [state, hPackage.basekeys]
        partition := by simp
        adaptive := ?_ }
    intro _
    refine ⟨0, ?_⟩
    have hInitial := adaptiveMinrunScanInvariant_initial state.listlen
      hPackage.listlenNonnegative (hListlen.le.trans hMax)
    simpa [state, hPackage.minrunState] using hInitial
  have hPending : PendingRunsCorrect lt
      (input.slice.entries.map SortSliceEntry.key) state 0 := by
    have hEmpty : state.pending = #[] := hPackage.pending
    refine ⟨hSafety.pendingLayout, ?_, ?_⟩
    · simp [hEmpty]
    · simp [StableOccurrencePermutation, canonicalOccurrenceSegment,
        pendingOccurrenceKeys, hEmpty]
  exact
    { safety := hSafety
      pendingRunsCorrect := hPending
      remainderEntries := scanRemainderEntriesMatch_initial_listSortInput
        (occurrenceComparator lt) input hMax
      entrySnapshot := EntrySnapshotPermutation.initial_merge_state
        (occurrenceComparator lt) input }

private theorem listSortScan_terminal_correct
    {lt : BoolComparator alpha} (horder : BoolStrictWeakOrder lt)
    {source : SortSlice alpha nu} {hasKeyfunc : Bool}
    {inputSize fuel : Nat}
    {state : MergeState (Occurrence alpha) nu}
    {lo scanned remaining : Nat} {reverse : Bool}
    (inv : ListSortScanCorrectnessInvariant lt source hasKeyfunc inputSize state
      lo scanned remaining) (hremaining : remaining = 0) :
    ∃ collapsed result,
      ListSortScanCollapseCorrectnessPost lt source hasKeyfunc inputSize fuel
        state lo scanned remaining reverse state collapsed result := by
  subst remaining
  have hscanned : scanned = inputSize := by
    have := inv.safety.partition
    omega
  have hlo : lo = inputSize := by
    rw [inv.safety.cursor, inv.safety.basekeys, hscanned]
    simp
  have hpending : state.pending.toList ≠ [] := by
    apply inv.pendingRunsCorrect.layout.pending_nonempty
    have := inv.safety.inputSizeLower
    omega
  rcases mergeForceCollapse_correct horder
      (source.entries.map SortSliceEntry.key) source state inputSize
      (by simpa [inv.safety.listlen] using inv.safety.inputSizeMax)
      hpending
      (by simpa [hscanned] using inv.pendingRunsCorrect)
      inv.entrySnapshot inv.safety.tempInvariant inv.safety.tempLive
      inv.safety.valuesMode inv.safety.comparator with
    ⟨collapsed, hcollapsed⟩
  have rawResultOfErasure {β : Type (max u v)} {traced : TraceResult β}
      {raw : Option β} {value : β} (herase : traced.erase = raw)
      (hsuccess : traced.result = some value) : raw = some value :=
    herase.symm.trans hsuccess
  have hcollapseRaw := rawResultOfErasure hcollapsed.safety.exactErasure hcollapsed.safety.resultEq
  have hscanFinish :
      listSortScan? fuel state lo 0 reverse inputSize =
        finishListSort? collapsed.state reverse inputSize 0 false := by
    cases fuel <;>
      simp [listSortScan?, hcollapseRaw, hcollapsed.safety.returnCode,
        hcollapsed.safety.resultFuel]
  rcases listSortScanTraced_safe fuel state lo scanned 0 reverse inputSize
      (occurrenceComparator lt) hasKeyfunc inv.safety (Nat.zero_le _) with
    ⟨result, hresult⟩
  have hscanResult := rawResultOfErasure hresult.exactErasure hresult.resultEq
  have hfinishResult :
      finishListSort? collapsed.state reverse inputSize 0 false = some result :=
    hscanFinish.symm.trans hscanResult
  have hfinalRun :=
    MergeForceCollapseCorrectnessPost.finalRunCorrect hcollapsed
  refine ⟨collapsed, result, ?_⟩
  exact
    { terminalInvariant := by simpa [hlo, hscanned] using inv
      collapseCorrectness := hcollapsed
      collapseResultEq := hcollapseRaw
      preFinishEquation := hscanFinish
      resultEq := hscanResult
      finishResultEq := hfinishResult
      returnCode := hresult.returnCode
      resultFuel := hresult.resultFuel
      finalRun := by simpa using hfinalRun
      collapsedSnapshot := hcollapsed.entrySnapshot }

/-- Repeating the public one-step correctness theorem reaches the actual
terminal `mergeForceCollapse?` call and then the actual finish call for either
value of `reverse`. No storage, layout, or semantic premise is added outside
the public combined scan invariant. -/
theorem listSortScan_complete_correct
    {lt : BoolComparator alpha} (horder : BoolStrictWeakOrder lt)
    {source : SortSlice alpha nu} {hasKeyfunc : Bool}
    {inputSize fuel : Nat}
    {state : MergeState (Occurrence alpha) nu}
    {lo scanned remaining : Nat} {reverse : Bool}
    (inv : ListSortScanCorrectnessInvariant lt source hasKeyfunc inputSize state
      lo scanned remaining)
    (hFuel : remaining ≤ fuel) :
    ∃ terminal collapsed result,
      ListSortScanCollapseCorrectnessPost lt source hasKeyfunc inputSize fuel
        state lo scanned remaining reverse terminal collapsed result := by
  induction fuel generalizing state lo scanned remaining with
  | zero =>
      exact ⟨state, listSortScan_terminal_correct horder inv (Nat.eq_zero_of_le_zero hFuel)⟩
  | succ nextFuel ih =>
      by_cases hremaining : remaining = 0
      · exact ⟨state, listSortScan_terminal_correct horder inv hremaining⟩
      · have hpositive : 0 < remaining := Nat.pos_of_ne_zero hremaining
        rcases listSortScan_step_correct (fuel := nextFuel) (reverse := reverse)
            horder inv hpositive with
          ⟨consumed, nextState, hstep⟩
        have hnextFuel : remaining - consumed ≤ nextFuel := by
          have hconsumedPositive := hstep.consumedPositive
          have hconsumedWithin := hstep.consumedWithin
          omega
        rcases ih hstep.nextInvariant hnextFuel with
          ⟨terminal, collapsed, result, hrest⟩
        refine ⟨terminal, collapsed, result, ?_⟩
        exact
          { hrest with
            preFinishEquation := hstep.scanEquation.trans hrest.preFinishEquation
            resultEq := hstep.scanEquation.trans hrest.resultEq }

/-- Forward mode performs no final reversal, so the successful result is exactly
the collapsed state with temporary storage released.  This cleanup corollary is
kept separate from the reverse-agnostic principal theorem. -/
theorem listSortScan_forward_correct
    {lt : BoolComparator alpha} (horder : BoolStrictWeakOrder lt)
    {source : SortSlice alpha nu} {hasKeyfunc : Bool}
    {inputSize fuel : Nat}
    {state : MergeState (Occurrence alpha) nu}
    {lo scanned remaining : Nat}
    (inv : ListSortScanCorrectnessInvariant lt source hasKeyfunc inputSize state
      lo scanned remaining)
    (hFuel : remaining ≤ fuel) :
    ∃ terminal collapsed result,
      ListSortScanCollapseCorrectnessPost lt source hasKeyfunc inputSize fuel
          state lo scanned remaining false terminal collapsed result ∧
        result.state = mergeFreemem collapsed.state ∧
        EntrySnapshotPermutation source result.state.data := by
  rcases listSortScan_complete_correct (reverse := false) horder inv hFuel with
    ⟨terminal, collapsed, result, hpost⟩
  have hfinished :
      result =
        { state := mergeFreemem collapsed.state
          returnCode := 0
          fuelExhausted := false } := by
    have h := hpost.finishResultEq
    simp [finishListSort?] at h
    exact h.symm
  have hsnapshot : EntrySnapshotPermutation source result.state.data := by
    rw [hfinished]
    change EntrySnapshotPermutation source (mergeFreemem collapsed.state).data
    unfold mergeFreemem
    split <;> exact hpost.collapsedSnapshot
  refine ⟨terminal, collapsed, result, hpost, ?_, hsnapshot⟩
  simp [hfinished]

end CPythonListsort
