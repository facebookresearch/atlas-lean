/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortTermination
public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.BinarysortCorrectness
public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.CountRunCorrectness
public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.FoundNewRunCorrectness
public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ScanCorrectnessSupport
public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ScanStepSupport

@[expose] public section

/-!
# Correctness of one forward scan iteration

This module stops at the recursive-call boundary of `listSortScan?`.  It
combines the already-reviewed safety invariant with pending-run correctness,
the whole-entry unscanned snapshot, and the persistent input permutation.
-/

namespace CPythonListsort

universe u v

variable {α : Type u} {ν : Type v}

/-- Full induction invariant for the occurrence-carrying forward scan. -/
structure ListSortScanCorrectnessInvariant
    (lt : BoolComparator α) (source : SortSlice α ν) (hasKeyfunc : Bool)
    (inputSize : Nat) (state : MergeState (Occurrence α) ν)
    (lo scanned remaining : Nat) : Prop where
  safety : ListSortScanInvariant (occurrenceComparator lt) hasKeyfunc inputSize
    state lo scanned remaining
  pendingRunsCorrect : PendingRunsCorrect lt
    (source.entries.map SortSliceEntry.key) state scanned
  remainderEntries : ScanRemainderEntriesMatch source state scanned
  entrySnapshot : EntrySnapshotPermutation source state.data

/-- Observable result of exactly one nonterminal scan iteration.  The equation
mentions the real raw evaluator and exposes the precise recursive call. -/
structure ListSortScanStepCorrectnessPost
    (lt : BoolComparator α) (source : SortSlice α ν) (hasKeyfunc : Bool)
    (inputSize fuel : Nat) (state : MergeState (Occurrence α) ν)
    (lo scanned remaining : Nat) (reverse : Bool)
    (consumed : Nat) (nextState : MergeState (Occurrence α) ν) : Prop where
  consumedPositive : 0 < consumed
  consumedWithin : consumed ≤ remaining
  consumedPrefixFrame : SortSlice.EqualOutsideRange state.data nextState.data
    state.basekeys (scanned + consumed)
  scanEquation :
    listSortScan? (fuel + 1) state lo remaining reverse inputSize =
      listSortScan? fuel nextState (lo + consumed) (remaining - consumed)
        reverse inputSize
  nextInvariant : ListSortScanCorrectnessInvariant lt source hasKeyfunc
    inputSize nextState (lo + consumed) (scanned + consumed)
      (remaining - consumed)

/-- Abstract form of the `foundNewRun_correct` call used by the step proof.
The concrete public theorem below instantiates this provider; keeping the core
parameterized also makes the merge dependency explicit. -/
private def FoundNewRunCorrectnessProvider
    (lt : BoolComparator α) (input : Array α) (source : SortSlice α ν) : Prop :=
  ∀ (state : MergeState (Occurrence α) ν) (scanned : Nat)
    (newRun : PendingRun),
    PendingRunsCorrect lt input state scanned →
    EntrySnapshotPermutation source state.data →
    state.key_compare = occurrenceComparator lt →
    state.listlen.toNat ≤ PY_LIST_MAX →
    PoweredPrefix state →
    newRun.base = state.basekeys + scanned →
    newRun.len.Nonnegative →
    0 < newRun.len.toNat →
    scanned + newRun.len.toNat ≤ state.listlen.toNat →
    TempStorageInv state.a state.alloced →
    state.a.Live →
    SortSlice.ValuesModeInvariant state.a.hasValues state.data →
    ∃ result,
      FoundNewRunCorrectnessPost lt input source state scanned newRun result

/-- Internal boundary between run formation (`count_run` plus optional
`binarysort`) and the policy/push phase.  The explicit `stable` field is the
whole-target premise/output at the binarysort boundary. -/
private structure ListSortRunFormationPost
    (lt : BoolComparator α) (source : SortSlice α ν) (hasKeyfunc : Bool)
    (inputSize fuel : Nat) (call : MergeState (Occurrence α) ν)
    (lo scanned remaining : Nat) (reverse : Bool)
    (formed : MergeState (Occurrence α) ν) (consumed : Nat) : Prop where
  positive : 0 < consumed
  within : consumed ≤ remaining
  listlen : formed.listlen = call.listlen
  basekeys : formed.basekeys = call.basekeys
  extent : formed.data.entries.size = call.data.entries.size
  hasValues : formed.a.hasValues = call.a.hasValues
  comparator : formed.key_compare = call.key_compare
  tempInvariant : TempStorageInv formed.a formed.alloced
  tempLive : formed.a.Live
  physicalBound :
    (MergeMemorySnapshot.ofState formed).PhysicalBound
  valuesMode : SortSlice.ValuesModeInvariant formed.a.hasValues formed.data
  poweredPrefix : PoweredPrefix formed
  pendingRunsCorrect : PendingRunsCorrect lt
    (source.entries.map SortSliceEntry.key) formed scanned
  entrySnapshot : EntrySnapshotPermutation source formed.data
  frame : SortSlice.EqualOutsideRange call.data formed.data
    (call.basekeys + scanned) consumed
  sorted : Sorted (occurrenceComparator lt)
    (sortSliceRangeKeys formed.data (call.basekeys + scanned) consumed)
  stable : StableOccurrencePermutation lt
    (canonicalOccurrenceSegment (source.entries.map SortSliceEntry.key)
      (call.basekeys + scanned) consumed)
    (sortSliceRangeKeys formed.data
      (call.basekeys + scanned) consumed).toList
  adaptiveAfter : 0 < remaining - consumed →
    ∃ calls, AdaptiveMinrunScanInvariant formed.listlen calls
      (scanned + consumed) formed.minrunState
  scanEquationBeforeFound :
    listSortScan? (fuel + 1) call lo remaining reverse inputSize =
      listSortAfterExtension?
        (fun nextState nextLo nextRemaining =>
          listSortScan? fuel nextState nextLo nextRemaining reverse inputSize)
        lo remaining reverse inputSize (formed, consumed, false)

/-- If `lo + k ≤ s.entries.size` holds in `Nat`, then the range of `k` entries
starting at `Int.ofNat lo` is in bounds for `s`. -/
private theorem SortSlice.RangeInBounds.of_add_le {s : SortSlice α ν}
    {lo k : Nat} (h : lo + k ≤ s.entries.size) :
    s.RangeInBounds (Int.ofNat lo) k :=
  ⟨Int.natCast_nonneg lo, by
    simpa only [Int.ofNat_eq_natCast, Nat.cast_add] using Int.ofNat_le.mpr h⟩

/-- `count_run` followed by the source-selected optional `binarysort` produces
one positive, sorted, canonically stable run and preserves every global scan
invariant not owned by `found_new_run`. -/
private theorem listSort_form_run_correct
    {lt : BoolComparator α} (horder : BoolStrictWeakOrder lt)
    {source : SortSlice α ν} {hasKeyfunc : Bool} {inputSize fuel : Nat}
    {state : MergeState (Occurrence α) ν} {lo scanned remaining : Nat}
    {reverse : Bool}
    (inv : ListSortScanCorrectnessInvariant lt source hasKeyfunc inputSize state
      lo scanned remaining)
    (hremaining : 0 < remaining) :
    ∃ formed consumed,
      ListSortRunFormationPost lt source hasKeyfunc inputSize fuel state lo
        scanned remaining reverse formed consumed := by
  have hremainingNe : remaining ≠ 0 := Nat.ne_of_gt hremaining
  have hremainingInput : remaining ≤ inputSize := by
    have hpartition := inv.safety.partition
    omega
  have hstopLeSize {k : Nat} (hk : k ≤ remaining) :
      lo + k ≤ state.data.entries.size := by
    rw [inv.safety.dataExtent, inv.safety.cursor, inv.safety.basekeys,
      Nat.zero_add]
    rw [← inv.safety.partition]
    exact Nat.add_le_add_left hk scanned
  have hrange : SortSlice.RangeInBounds state.data (Int.ofNat lo) remaining :=
    .of_add_le (hstopLeSize le_rfl)
  have hremainingSsize : remaining ≤ PY_SSIZE_T_MAX := by
    have hMaxLe : PY_LIST_MAX ≤ PY_SSIZE_T_MAX := by
      norm_num [PY_LIST_MAX, PY_SSIZE_T_MAX, PY_OBJECT_PTR_BYTES]
    exact hremainingInput.trans (inv.safety.inputSizeMax.trans hMaxLe)
  have hstart := inv.safety.cursor
  have hremainingEq : state.listlen.toNat - scanned = remaining := by
    rw [inv.safety.listlen]
    have hpartition := inv.safety.partition
    omega
  have hcanonical : CountRunCanonicalRange lt state.data lo remaining := by
    have hcanonical' := inv.remainderEntries.countRunCanonicalRange (lt := lt)
    simpa [hstart, hremainingEq] using hcanonical'
  rcases countRun_correct lt horder state state.data (Int.ofNat lo) remaining
      inv.safety.comparator hrange hremaining hremainingSsize
      inv.safety.valuesMode hcanonical with
    ⟨counted, hcounted⟩
  have hcountRaw : countRun? state state.data (Int.ofNat lo) remaining =
      some counted := by
    rw [← hcounted.safety.exactErasure]
    simpa [TraceResult.erase] using hcounted.safety.resultEq
  let next := fun (nextState : MergeState (Occurrence α) ν) nextLo nextRemaining =>
    listSortScan? fuel nextState nextLo nextRemaining reverse inputSize
  have hscanCount :
      listSortScan? (fuel + 1) state lo remaining reverse inputSize =
        listSortAfterCount? next state lo remaining reverse inputSize counted := by
    rw [listSortScan?]
    simp only [hremainingNe, ite_false, hcountRaw]
    rfl
  have hcountedValid :
      ¬(counted.length = 0 ∨ remaining < counted.length) := by
    have hpositive := hcounted.lengthBounds.1
    have hwithin := hcounted.lengthBounds.2
    omega
  let countedState : MergeState (Occurrence α) ν :=
    { state with data := counted.slice }
  have hcountFrame : SortSlice.EqualOutsideRange state.data counted.slice lo
      counted.length := hcounted.frame
  have hcountSnapshot := inv.entrySnapshot.preserve_countRun hcounted
    (hstopLeSize hcounted.lengthBounds.2)
  have hCountSorted : Sorted (occurrenceComparator lt)
      (sortSliceRangeKeys counted.slice lo counted.length) := hcounted.sorted
  have hCountStable {n : Nat} (hlo : counted.length ≤ n) (hhi : n ≤ remaining) :
      StableOccurrencePermutation lt
        (canonicalOccurrenceSegment (source.entries.map SortSliceEntry.key) lo n)
        (sortSliceRangeKeys counted.slice lo n).toList := by
    rw [hstart]
    exact hcounted.stable_for_forced_range inv.remainderEntries hstart hlo
      (by rw [hremainingEq]; exact hhi)
  rcases inv.safety.adaptive hremaining with ⟨calls, hAdaptive⟩
  have hAdaptiveCounted : AdaptiveMinrunScanInvariant countedState.listlen calls
      scanned countedState.minrunState := by
    simpa [countedState, MergeState.minrunState] using hAdaptive
  have hActive : scanned < countedState.listlen.toNat := by
    simp only [countedState]
    rw [inv.safety.listlen]
    have hpartition := inv.safety.partition
    omega
  have hStep := adaptiveMinrun_step_facts hAdaptiveCounted hActive
  let nextMinrun := minrunNext countedState.minrunState
  let installed := installMinrunState countedState nextMinrun.state
  let target := nextMinrun.result.toNat
  let force := min remaining target
  have hForcePositive : 1 ≤ force := le_min hremaining hStep.targetPositive
  have hForceRemaining : force ≤ remaining := min_le_left _ _
  have hForceTarget : force ≤ target := min_le_right _ _
  -- A run covering the clipped target suffices in both branches. Only the
  -- resulting slice and its length vary; the minrun update is the same.
  have hFormation (slice : SortSlice (Occurrence α) ν) (consumed : Nat)
      (hmin : force ≤ consumed) (hwithin : consumed ≤ remaining)
      (hframe : SortSlice.EqualOutsideRange state.data slice lo consumed)
      (hmode : SortSlice.ValuesModeInvariant state.a.hasValues slice)
      (hsnapshot : EntrySnapshotPermutation source slice)
      (hsorted : Sorted (occurrenceComparator lt) (sortSliceRangeKeys slice lo consumed))
      (hstable : StableOccurrencePermutation lt
        (canonicalOccurrenceSegment (source.entries.map SortSliceEntry.key) lo consumed)
        (sortSliceRangeKeys slice lo consumed).toList) :
      let formed := { installed with data := slice }
      listSortScan? (fuel + 1) state lo remaining reverse inputSize =
        listSortAfterExtension? next lo remaining reverse inputSize (formed, consumed, false) →
      ListSortRunFormationPost lt source hasKeyfunc inputSize fuel state lo
        scanned remaining reverse formed consumed := by
    intro formed heq
    rw [hstart] at hframe hsorted hstable
    refine
      { positive := hForcePositive.trans hmin
        within := hwithin
        listlen := rfl
        basekeys := rfl
        extent := hframe.size_eq.symm
        hasValues := rfl
        comparator := rfl
        tempInvariant := inv.safety.tempInvariant
        tempLive := inv.safety.tempLive
        physicalBound := inv.safety.physicalSlotsBound
        valuesMode := hmode
        poweredPrefix := inv.safety.poweredPrefix
        pendingRunsCorrect := inv.pendingRunsCorrect.preserve_unscanned_update rfl rfl rfl hframe
        entrySnapshot := hsnapshot
        frame := hframe
        sorted := hsorted
        stable := hstable
        adaptiveAfter := ?_
        scanEquationBeforeFound := heq }
    intro hStillActive
    have hTargetConsumed : target ≤ consumed :=
      (min_le_iff.mp hmin).resolve_left (Nat.not_le_of_gt (Nat.sub_pos_iff_lt.mp hStillActive))
    have hNextScanned : scanned + consumed ≤ countedState.listlen.toNat := by
      change scanned + consumed ≤ state.listlen.toNat
      rw [inv.safety.listlen, ← inv.safety.partition]
      exact Nat.add_le_add_left hwithin scanned
    exact ⟨calls + 1, hAdaptiveCounted.advance hActive hTargetConsumed hNextScanned⟩
  have hRunMax := hcounted.lengthBounds.2.trans
    (hremainingInput.trans inv.safety.inputSizeMax)
  have hSignedCompare : (BitVec.ofNat 64 counted.length : PySSize).slt nextMinrun.result =
      decide (counted.length < target) := by
    rw [pySSize_slt_eq_nat_lt _ _ (listSizeWord_nonnegative hRunMax)
      (pySSize_nonnegative_of_toNat_le_maxMinrun _ hStep.targetMax), listSizeWord_toNat hRunMax]
  unfold listSortAfterCount? at hscanCount
  simp only [hcounted.safety.resultFuel, Bool.false_eq_true, ite_false, hcountedValid] at hscanCount
  rw [hSignedCompare, ← Nat.min_def] at hscanCount
  simp only [decide_eq_true_eq] at hscanCount
  by_cases hExtend : counted.length < target
  · have hRunForce : counted.length ≤ force := le_min hcounted.lengthBounds.2 hExtend.le
    have hInstalledStop : lo + force ≤ installed.data.entries.size := by
      change lo + force ≤ counted.slice.entries.size
      rw [← hcountFrame.size_eq]
      exact hstopLeSize hForceRemaining
    rcases binarysort_correct horder
        (canonicalOccurrenceSegment (source.entries.map SortSliceEntry.key) lo force)
        installed inv.safety.comparator installed.data lo force counted.length
        hForcePositive hRunForce (hForceTarget.trans hStep.targetMax) (.of_add_le hInstalledStop)
        hcounted.safety.valuesMode hCountSorted (hCountStable hRunForce hForceRemaining) with
      ⟨sorted, hsorted⟩
    have hbinaryRaw : binarysort? installed installed.data (Int.ofNat lo) force
        counted.length = some sorted := by
      rw [← hsorted.safety.exactErasure]
      simpa [TraceResult.erase] using hsorted.safety.resultEq
    have hFrame := hcountFrame.widen le_rfl (Nat.add_le_add_left hRunForce lo)
    refine ⟨_, force, hFormation sorted.slice force le_rfl hForceRemaining
      (hFrame.trans hsorted.frame) hsorted.safety.valuesMode
      (hcountSnapshot.preserve_binarysort hsorted hInstalledStop) hsorted.sorted hsorted.stable ?_⟩
    rw [ite_eq_left hExtend, hbinaryRaw] at hscanCount
    simpa only [hsorted.safety.resultFuel] using hscanCount
  · have hForceRun : force ≤ counted.length := hForceTarget.trans (Nat.le_of_not_gt hExtend)
    refine ⟨installed, counted.length, hFormation counted.slice counted.length hForceRun
      hcounted.lengthBounds.2 hcountFrame hcounted.safety.valuesMode hcountSnapshot
      hCountSorted (hCountStable le_rfl hcounted.lengthBounds.2) ?_⟩
    rw [ite_eq_right hExtend] at hscanCount
    exact hscanCount

/-- Assemble the semantic and safety invariants after a correct
`found_new_run` result and the transcription's unconditional push. -/
private theorem scanInvariant_after_correct_push
    {lt : BoolComparator α} {source : SortSlice α ν} {hasKeyfunc : Bool}
    {inputSize : Nat} {call formed : MergeState (Occurrence α) ν}
    {lo scanned remaining consumed : Nat}
    (inv : ListSortScanCorrectnessInvariant lt source hasKeyfunc inputSize call
      lo scanned remaining)
    (found : FoundNewRunResult (Occurrence α) ν)
    (hformedListlen : formed.listlen = call.listlen)
    (hformedBasekeys : formed.basekeys = call.basekeys)
    (hformedExtent : formed.data.entries.size = call.data.entries.size)
    (hformedHasValues : formed.a.hasValues = call.a.hasValues)
    (hformedComparator : formed.key_compare = call.key_compare)
    (hformedPhysical :
      (MergeMemorySnapshot.ofState formed).PhysicalBound)
    (hformedFrame : SortSlice.EqualOutsideRange call.data formed.data
      (call.basekeys + scanned) consumed)
    (hnewSorted : Sorted (occurrenceComparator lt)
      (sortSliceRangeKeys formed.data (call.basekeys + scanned) consumed))
    (hnewStable : StableOccurrencePermutation lt
      (canonicalOccurrenceSegment
        (source.entries.map SortSliceEntry.key)
        (call.basekeys + scanned) consumed)
      (sortSliceRangeKeys formed.data
        (call.basekeys + scanned) consumed).toList)
    (hpositive : 0 < consumed)
    (hwithin : consumed ≤ remaining)
    (hAdaptiveAfter : 0 < remaining - consumed →
      ∃ calls, AdaptiveMinrunScanInvariant formed.listlen calls
        (scanned + consumed) formed.minrunState)
    (hfound : FoundNewRunCorrectnessPost lt
      (source.entries.map SortSliceEntry.key) source formed scanned
      { base := lo, len := BitVec.ofNat 64 consumed, power := none } found) :
    let newRun : PendingRun :=
      { base := lo, len := BitVec.ofNat 64 consumed, power := none }
    let nextState := pushPendingRun found.state newRun
    SortSlice.EqualOutsideRange call.data nextState.data call.basekeys
        (scanned + consumed) ∧
      ListSortScanCorrectnessInvariant lt source hasKeyfunc inputSize nextState
        (lo + consumed) (scanned + consumed) (remaining - consumed) := by
  let newRun : PendingRun :=
    { base := lo, len := BitVec.ofNat 64 consumed, power := none }
  let nextState := pushPendingRun found.state newRun
  have hremainingInput : remaining ≤ inputSize := by
    have hpartition := inv.safety.partition
    omega
  have hconsumedMax : consumed ≤ PY_LIST_MAX := by
    exact hwithin.trans (hremainingInput.trans inv.safety.inputSizeMax)
  have hrunNat : newRun.len.toNat = consumed := by
    simpa [newRun] using listSizeWord_toNat hconsumedMax
  have hnewBaseCall : newRun.base = call.basekeys + scanned := by
    simpa [newRun] using inv.safety.cursor
  have hnewBaseFormed : newRun.base = formed.basekeys + scanned := by
    rw [hformedBasekeys]
    exact hnewBaseCall
  have hfoundRangeKeys := hfound.consumedFrame.keys_eq_of_disjoint
    newRun.base newRun.len.toNat (Or.inr (by rw [hnewBaseFormed]))
  have hnewSortedFound : Sorted (occurrenceComparator lt)
      (pendingRunOccurrenceKeys found.state newRun) := by
    rw [pendingRunOccurrenceKeys_eq_sortSliceRangeKeys]
    rw [← hfoundRangeKeys]
    simpa [hnewBaseCall, hrunNat] using hnewSorted
  have hnewStableFound : StableOccurrencePermutation lt
      (canonicalOccurrenceSegment
        (source.entries.map SortSliceEntry.key)
        (found.state.basekeys + scanned) newRun.len.toNat)
      (pendingRunOccurrenceKeys found.state newRun).toList := by
    rw [pendingRunOccurrenceKeys_eq_sortSliceRangeKeys]
    rw [← hfoundRangeKeys]
    rw [hfound.safety.stableFrame.basekeys, hrunNat, hformedBasekeys]
    simpa [hnewBaseCall] using hnewStable
  have hnextPending := hfound.pendingRunsCorrect.pushPendingRun
    hfound.safety.readyToPush hnewSortedFound hnewStableFound
  have hnextPending' : PendingRunsCorrect lt
      (source.entries.map SortSliceEntry.key) nextState
      (scanned + consumed) := by
    change PendingRunsCorrect lt (source.entries.map SortSliceEntry.key)
      (pushPendingRun found.state newRun) (scanned + consumed)
    rw [← hrunNat]
    exact hnextPending
  have hformedPrefix : SortSlice.EqualOutsideRange call.data formed.data
      call.basekeys (scanned + consumed) := by
    apply hformedFrame.widen
    · omega
    · omega
  have hfoundPrefix : SortSlice.EqualOutsideRange formed.data found.state.data
      call.basekeys (scanned + consumed) := by
    have hwiden := hfound.consumedFrame.widen
      (bigStart := call.basekeys) (bigCount := scanned + consumed)
      (by rw [hformedBasekeys]) (by rw [hformedBasekeys]; omega)
    exact hwiden
  have hprefixFrame : SortSlice.EqualOutsideRange call.data nextState.data
      call.basekeys (scanned + consumed) := by
    have htrans := hformedPrefix.trans hfoundPrefix
    simpa [nextState, pushPendingRun] using htrans
  have hconsumedRemainder :
      consumed ≤ call.listlen.toNat - scanned := by
    rw [inv.safety.listlen]
    have hpartition := inv.safety.partition
    omega
  have hremainderFormed := inv.remainderEntries.advance hconsumedRemainder
    hformedBasekeys hformedListlen hformedFrame
  have hfoundOldPrefix : SortSlice.EqualOutsideRange formed.data found.state.data
      formed.basekeys (scanned + consumed) := by
    exact hfound.consumedFrame.widen le_rfl (by omega)
  have hremainderFound := hremainderFormed.preserve_consumed_update
    hfound.safety.stableFrame.basekeys hfound.safety.stableFrame.listlen
    hfoundOldPrefix
  have hnextRemainder : ScanRemainderEntriesMatch source nextState
      (scanned + consumed) := by
    exact
      { scanned_le := by
          simpa [nextState, pushPendingRun] using hremainderFound.scanned_le
        state_stop_le := by
          simpa [nextState, pushPendingRun] using hremainderFound.state_stop_le
        source_stop_le := by
          simpa [nextState, pushPendingRun] using hremainderFound.source_stop_le
        entries_eq := by
          simpa [nextState, pushPendingRun] using hremainderFound.entries_eq }
  have hnextSnapshot : EntrySnapshotPermutation source nextState.data := by
    simpa [nextState, pushPendingRun] using hfound.entrySnapshot
  have hnextSafety := listSortScanInvariant_after_push
    (occurrenceComparator lt) hasKeyfunc inputSize formed lo scanned remaining
    consumed found inv.safety.inputSizeLower inv.safety.inputSizeMax
    (by rw [hformedListlen, inv.safety.listlen])
    (by rw [hformedListlen]; exact inv.safety.listlenNonnegative)
    (by rw [hformedBasekeys]; exact inv.safety.basekeys)
    (by rw [hformedExtent]; exact inv.safety.dataExtent)
    (by rw [hformedBasekeys]; exact inv.safety.cursor)
    inv.safety.partition hwithin
    hformedPhysical
    (hformedHasValues.trans inv.safety.hasValues)
    (hformedComparator.trans inv.safety.comparator)
    hAdaptiveAfter hfound.safety
  refine ⟨hprefixFrame, ?_⟩
  exact
    { safety := by simpa [nextState, newRun] using hnextSafety
      pendingRunsCorrect := by
        exact hnextPending'
      remainderEntries := hnextRemainder
      entrySnapshot := hnextSnapshot }

/-- Core one-iteration theorem with the semantic `found_new_run` theorem made
explicit.  The public theorem below supplies the concrete provider. -/
private theorem listSortScan_step_correct_of_provider
    {lt : BoolComparator α} (horder : BoolStrictWeakOrder lt)
    {source : SortSlice α ν} {hasKeyfunc : Bool} {inputSize fuel : Nat}
    {state : MergeState (Occurrence α) ν} {lo scanned remaining : Nat}
    {reverse : Bool}
    (foundCorrect : FoundNewRunCorrectnessProvider lt
      (source.entries.map SortSliceEntry.key) source)
    (inv : ListSortScanCorrectnessInvariant lt source hasKeyfunc inputSize state
      lo scanned remaining)
    (hremaining : 0 < remaining) :
    ∃ consumed nextState,
      ListSortScanStepCorrectnessPost lt source hasKeyfunc inputSize fuel state
        lo scanned remaining reverse consumed nextState := by
  rcases listSort_form_run_correct (fuel := fuel) (reverse := reverse) horder inv
      hremaining with
    ⟨formed, consumed, hformed⟩
  let newRun : PendingRun :=
    { base := lo, len := BitVec.ofNat 64 consumed, power := none }
  have hremainingInput : remaining ≤ inputSize := by
    have hpartition := inv.safety.partition
    omega
  have hconsumedMax : consumed ≤ PY_LIST_MAX :=
    hformed.within.trans (hremainingInput.trans inv.safety.inputSizeMax)
  have hrunNat : newRun.len.toNat = consumed := by
    simpa [newRun] using listSizeWord_toNat hconsumedMax
  have hrunNonnegative : newRun.len.Nonnegative := by
    simpa [newRun] using listSizeWord_nonnegative hconsumedMax
  have hrunPositive : 0 < newRun.len.toNat := by
    rw [hrunNat]
    exact hformed.positive
  have hrunBase : newRun.base = formed.basekeys + scanned := by
    rw [hformed.basekeys]
    simpa [newRun] using inv.safety.cursor
  have hrunWithin : scanned + newRun.len.toNat ≤ formed.listlen.toNat := by
    calc
      scanned + newRun.len.toNat = scanned + consumed := by rw [hrunNat]
      _ ≤ scanned + remaining := Nat.add_le_add_left hformed.within scanned
      _ = inputSize := inv.safety.partition
      _ = formed.listlen.toNat := by
        rw [hformed.listlen, inv.safety.listlen]
  have hformedMax : formed.listlen.toNat ≤ PY_LIST_MAX := by
    rw [hformed.listlen, inv.safety.listlen]
    exact inv.safety.inputSizeMax
  rcases foundCorrect formed scanned newRun hformed.pendingRunsCorrect
      hformed.entrySnapshot
      (hformed.comparator.trans inv.safety.comparator) hformedMax
      hformed.poweredPrefix hrunBase hrunNonnegative hrunPositive hrunWithin
      hformed.tempInvariant hformed.tempLive hformed.valuesMode with
    ⟨found, hfound⟩
  let nextState := pushPendingRun found.state newRun
  have hassembled := scanInvariant_after_correct_push inv found
    hformed.listlen hformed.basekeys hformed.extent hformed.hasValues
    hformed.comparator hformed.physicalBound hformed.frame hformed.sorted hformed.stable
    hformed.positive hformed.within hformed.adaptiveAfter hfound
  have hprefix : SortSlice.EqualOutsideRange state.data nextState.data
      state.basekeys (scanned + consumed) := by
    simpa [nextState, newRun] using hassembled.1
  have hnextInvariant : ListSortScanCorrectnessInvariant lt source hasKeyfunc
      inputSize nextState (lo + consumed) (scanned + consumed)
        (remaining - consumed) := by
    simpa [nextState, newRun] using hassembled.2
  have hfoundRawWord : foundNewRun? formed newRun.len.toNat = some found := by
    rw [← hfound.safety.exactErasure]
    simpa [TraceResult.erase] using hfound.safety.resultEq
  have hfoundRaw : foundNewRun? formed consumed = some found := by
    simpa [hrunNat] using hfoundRawWord
  have hvalid : ¬(consumed = 0 ∨ remaining < consumed) := by
    intro hbad
    rcases hbad with hzero | htooLong
    · exact (Nat.ne_of_gt hformed.positive) hzero
    · exact (Nat.not_lt_of_ge hformed.within) htooLong
  have hscanEquation :
      listSortScan? (fuel + 1) state lo remaining reverse inputSize =
        listSortScan? fuel nextState (lo + consumed) (remaining - consumed)
          reverse inputSize := by
    rw [hformed.scanEquationBeforeFound]
    unfold listSortAfterExtension?
    simp only [Bool.false_eq_true, if_false, hvalid, hfoundRaw,
      hfound.safety.returnCode, hfound.safety.resultFuel, Bool.not_false,
      and_self, if_true]
    rfl
  exact
    ⟨consumed, nextState,
      { consumedPositive := hformed.positive
        consumedWithin := hformed.within
        consumedPrefixFrame := hprefix
        scanEquation := hscanEquation
        nextInvariant := hnextInvariant }⟩

/-- One complete nonterminal iteration of the real `listSortScan?` evaluator.
The returned state is exactly the evaluator's recursive-call state, carries
the full semantic scan invariant, and may include any strict-power merges
performed before the unconditional pending-run push. -/
theorem listSortScan_step_correct
    {lt : BoolComparator α} (horder : BoolStrictWeakOrder lt)
    {source : SortSlice α ν} {hasKeyfunc : Bool} {inputSize fuel : Nat}
    {state : MergeState (Occurrence α) ν} {lo scanned remaining : Nat}
    {reverse : Bool}
    (inv : ListSortScanCorrectnessInvariant lt source hasKeyfunc inputSize state
      lo scanned remaining)
    (hremaining : 0 < remaining) :
    ∃ consumed nextState,
      ListSortScanStepCorrectnessPost lt source hasKeyfunc inputSize fuel state
        lo scanned remaining reverse consumed nextState := by
  apply listSortScan_step_correct_of_provider horder ?_ inv hremaining
  intro formed formedScanned newRun hcorrect hsnapshot hcompare hmax hpowered
    hnewBase hnewNonnegative hnewPositive hnewWithin hInv hLive hMode
  exact foundNewRun_correct horder (source.entries.map SortSliceEntry.key)
    source formed formedScanned newRun hcorrect hsnapshot hcompare hmax hpowered
    hnewBase hnewNonnegative hnewPositive hnewWithin hInv hLive hMode

/-! ## Concrete branch witnesses -/

private def scanStepRegressionLt : BoolComparator Nat :=
  fun left right => decide (left < right)

private def scanStepRegressionEntry (value origin payload : Nat) :
    SortSliceEntry (Occurrence Nat) Nat :=
  { key := { value := value, origin := origin }, value := some payload }

private def scanStepExtensionSlice : SortSlice (Occurrence Nat) Nat :=
  { entries :=
      #[scanStepRegressionEntry 99 0 10,
        scanStepRegressionEntry 3 1 11,
        scanStepRegressionEntry 1 2 12,
        scanStepRegressionEntry 2 3 13,
        scanStepRegressionEntry 0 4 14,
        scanStepRegressionEntry 77 5 15] }

set_option backward.privateInPublic true in
private def scanStepExtensionState : MergeState (Occurrence Nat) Nat :=
  (initialMergeState (occurrenceComparator scanStepRegressionLt) true
    scanStepExtensionSlice).1

private structure ScanStepExtensionRegressionView where
  returnCode : Int
  fuelExhausted : Bool
  pending : List (Nat × Nat)
  entries : List (Nat × Nat × Option Nat)
  deriving DecidableEq, Repr

set_option backward.privateInPublic true in
private def scanStepExtensionRegressionView
    (result : ListSortImplResult (Occurrence Nat) Nat) :
    ScanStepExtensionRegressionView :=
  { returnCode := result.returnCode
    fuelExhausted := result.fuelExhausted
    pending := result.state.pending.toList.map (fun run =>
      (run.base, run.len.toNat))
    entries := result.state.data.entries.toList.map (fun entry =>
      (entry.key.value, entry.key.origin, entry.value)) }

set_option backward.privateInPublic true in
private def scanStepExtensionRegressionExpected :
    ScanStepExtensionRegressionView :=
  { returnCode := 0
    fuelExhausted := false
    pending := [(1, 4)]
    entries :=
      [(99, 0, some 10), (0, 4, some 14), (1, 2, some 12),
       (2, 3, some 13), (3, 1, some 11), (77, 5, some 15)] }

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
set_option maxRecDepth 100000 in
/-- Concrete extension witness through the real scan evaluator.  `count_run`
finds only the descending pair, while the scan sorts the full forced range of
four; the keyed payloads travel with their occurrences and both outside
sentinels remain byte-for-byte observable. -/
theorem listSortScan_short_run_extension_regression :
    (countRun? scanStepExtensionState scanStepExtensionState.data 1 4).map
        (fun counted => counted.length) = some 2 ∧
      (listSortScan? 1 scanStepExtensionState 1 4 false 6).map
        scanStepExtensionRegressionView =
        some scanStepExtensionRegressionExpected := by
  constructor <;> decide

end CPythonListsort
