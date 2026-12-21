/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.MergeAt
import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.MergeAtCorrectness
import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.FoundNewRunCorrectness
import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.MergeForceCollapseCorrectness
import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ScanStepCorrectness
import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ListSortCorrectness
import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergeMemorySafety
import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortMergePolicy
import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.PowerSortPolicyCost

/-!
# Kernel-checked regressions for CPython listsort

Concrete executions of the transcribed evaluator, checked by kernel reduction
(`decide +kernel`). This file is not a module: it imports the whole bodies of the
core definitions, such as `Array.eraseIdx`, that module files do not expose to the
kernel. No declaration depends on these regressions.
-/

namespace CPythonListsort

universe u v

/-! ### From `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.MergeAt` -/

private def mergeAtSlideExampleState : MergeState Nat Nat :=
  { min_gallop := MIN_GALLOP
    listlen := 3
    basekeys := 0
    data :=
      { entries :=
          #[{ key := 1, value := none },
            { key := 2, value := none },
            { key := 3, value := none }] }
    a := { cells := #[], backing := .inline, hasValues := false }
    alloced := 0
    pending :=
      #[{ base := 0, len := 1, power := some 4 },
        { base := 1, len := 1, power := some 7 },
        { base := 2, len := 1, power := none }]
    key_compare := fun left right => decide (left < right)
    mr_current := 0
    mr_e := 0
    mr_mask := 0 }

/-- When `i` is third-last, the unrelated final run slides left.  This input
also pins that trimming all of A returns only after the pending-stack update
and that the combined run retains the old left run's power. -/
theorem mergeAt_slide_regression :
    (mergeAt? mergeAtSlideExampleState 0).map
        (fun result =>
          (result.returnCode, result.fuelExhausted,
            result.state.pending.toList)) =
      some
        (0, false,
          [{ base := 0, len := 2, power := some 4 },
           { base := 2, len := 1, power := none }]) := by
  decide +kernel

/-! ### From `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.MergeAtCorrectness` -/

private def mergeAtThirdLastSlideRegressionState : MergeState Nat Nat :=
  { min_gallop := MIN_GALLOP
    listlen := 3
    basekeys := 0
    data :=
      { entries :=
          #[{ key := 1, value := none },
            { key := 2, value := none },
            { key := 3, value := none }] }
    a := { cells := #[], backing := .inline, hasValues := false }
    alloced := 0
    pending :=
      #[{ base := 0, len := 1, power := some 4 },
        { base := 1, len := 1, power := some 7 },
        { base := 2, len := 1, power := none }]
    key_compare := fun left right => decide (left < right)
    mr_current := 0
    mr_e := 0
    mr_mask := 0 }

/-- Concrete third-last execution both merges the selected pair and slides the
unrelated last run into the vacated slot. -/
theorem mergeAt_thirdLast_slide_regression :
    (mergeAt? mergeAtThirdLastSlideRegressionState 0).map
        (fun result =>
          (result.returnCode, result.fuelExhausted,
            result.state.pending.toList)) =
      some
        (0, false,
          [{ base := 0, len := 2, power := some 4 },
           { base := 2, len := 1, power := none }]) := by
  decide +kernel

/-! ### From `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.FoundNewRunCorrectness` -/

private def foundNewRunTakenMergeLt : BoolComparator Nat :=
  fun left right => decide (left < right)

private def foundNewRunTakenMergeEntry (value origin : Nat) :
    SortSliceEntry (Occurrence Nat) PUnit :=
  { key := { value := value, origin := origin }, value := none }

private def foundNewRunTakenMergeState : MergeState (Occurrence Nat) PUnit :=
  { min_gallop := MIN_GALLOP
    listlen := 3
    basekeys := 0
    data :=
      { entries :=
          #[foundNewRunTakenMergeEntry 2 0,
            foundNewRunTakenMergeEntry 1 1,
            foundNewRunTakenMergeEntry 3 2] }
    a := { cells := #[], backing := .inline, hasValues := false }
    alloced := 0
    pending :=
      #[{ base := 0, len := 1, power := some 3 },
        { base := 1, len := 1, power := none }]
    key_compare := occurrenceComparator foundNewRunTakenMergeLt
    mr_current := 0
    mr_e := 0
    mr_mask := 0 }

/-- Concrete anti-vacuity witness for the strict collapse branch: the stored
power `3` exceeds the incoming power `2`, so the real loop merges the two
one-element runs, observably reorders `2,1` to `1,2`, shrinks the stack, and
then writes power `2` on the combined run. -/
theorem foundNewRunLoop_taken_merge_regression :
    (foundNewRunLoop? 2 foundNewRunTakenMergeState 2).map
        (fun result => result.returnCode) = some 0 ∧
      (foundNewRunLoop? 2 foundNewRunTakenMergeState 2).map
        (fun result => result.fuelExhausted) = some false ∧
      (foundNewRunLoop? 2 foundNewRunTakenMergeState 2).map
        (fun result => result.state.pending.toList.map fun run =>
          (run.base, run.len.toNat, run.power)) =
        some [(0, 2, some 2)] ∧
      (foundNewRunLoop? 2 foundNewRunTakenMergeState 2).map
        (fun result => result.state.data.entries.toList.map fun entry =>
          (entry.key.value, entry.key.origin)) =
        some [(1, 1), (2, 0), (3, 2)] := by
  decide +kernel

/-! ### From `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.MergeForceCollapseCorrectness` -/

private def forceCollapseCorrectnessRegressionLt : BoolComparator Nat :=
  fun _ _ => false

private def forceCollapseCorrectnessRegressionEntry
    (origin payload : Nat) : SortSliceEntry (Occurrence Nat) Nat :=
  { key := { value := 7, origin := origin }, value := some payload }

private def forceCollapseCorrectnessRegressionState :
    MergeState (Occurrence Nat) Nat :=
  { min_gallop := MIN_GALLOP
    listlen := 3
    basekeys := 0
    data :=
      { entries :=
          #[forceCollapseCorrectnessRegressionEntry 0 10,
            forceCollapseCorrectnessRegressionEntry 1 20,
            forceCollapseCorrectnessRegressionEntry 2 30] }
    a := { cells := #[], backing := .inline, hasValues := true }
    alloced := 0
    pending :=
      #[{ base := 0, len := 1, power := some 1 },
        { base := 1, len := 1, power := some 2 },
        { base := 2, len := 1, power := none }]
    key_compare := occurrenceComparator forceCollapseCorrectnessRegressionLt
    mr_current := 0
    mr_e := 0
    mr_mask := 0 }

private structure ForceCollapseCorrectnessRegressionView where
  returnCode : Int
  fuelExhausted : Bool
  pending : List (Nat × Nat)
  entries : List (Nat × Nat × Option Nat)
  deriving DecidableEq, Repr

private def forceCollapseCorrectnessRegressionView
    (result : MergeForceCollapseResult (Occurrence Nat) Nat) :
    ForceCollapseCorrectnessRegressionView :=
  { returnCode := result.returnCode
    fuelExhausted := result.fuelExhausted
    pending := result.state.pending.toList.map (fun run =>
      (run.base, run.len.toNat))
    entries := result.state.data.entries.toList.map (fun entry =>
      (entry.key.value, entry.key.origin, entry.value)) }

private def forceCollapseCorrectnessRegressionExpected :
    ForceCollapseCorrectnessRegressionView :=
  { returnCode := 0
    fuelExhausted := false
    pending := [(0, 3)]
    entries := [(7, 0, some 10), (7, 1, some 20), (7, 2, some 30)] }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
-- Kernel evaluation unfolds two complete merge continuations and their loops.
/-- A concrete three-run execution of the real evaluator returns one
three-element run.  All underlying keys compare equal, yet absolute-origin
order and the paired payloads survive the complete collapse. -/
theorem mergeForceCollapse_threeRun_equalKey_payload_regression :
    (mergeForceCollapse? forceCollapseCorrectnessRegressionState).map
        forceCollapseCorrectnessRegressionView =
      some forceCollapseCorrectnessRegressionExpected := by
  decide +kernel

/-! ### From `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ScanStepCorrectness` -/

private def scanStepRegressionLt : BoolComparator Nat :=
  fun left right => decide (left < right)

private def scanStepNoExtensionSlice : SortSlice (Occurrence Nat) PUnit :=
  { entries := (Array.range 64).map fun index =>
      ({ key := { value := index, origin := index }, value := none } :
        SortSliceEntry (Occurrence Nat) PUnit) }

private def scanStepNoExtensionState : MergeState (Occurrence Nat) PUnit :=
  let initialized :=
    (initialMergeState (occurrenceComparator scanStepRegressionLt) false
      scanStepNoExtensionSlice).1
  { initialized with
    pending := #[{ base := 0, len := BitVec.ofNat 64 24, power := none }] }

private def scanStepPolicyMergeEntry (value origin : Nat) :
    SortSliceEntry (Occurrence Nat) PUnit :=
  { key := { value := value, origin := origin }, value := none }

private def scanStepPolicyMergeState : MergeState (Occurrence Nat) PUnit :=
  { min_gallop := MIN_GALLOP
    listlen := 3
    basekeys := 0
    data :=
      { entries :=
          #[scanStepPolicyMergeEntry 2 0,
            scanStepPolicyMergeEntry 1 1,
            scanStepPolicyMergeEntry 3 2] }
    a := { cells := #[], backing := .inline, hasValues := false }
    alloced := 0
    pending :=
      #[{ base := 0, len := 1, power := some 3 },
        { base := 1, len := 1, power := none }]
    key_compare := occurrenceComparator scanStepRegressionLt
    mr_current := 0
    mr_e := 0
    mr_mask := 0 }

set_option maxRecDepth 100000 in
/-- Concrete no-extension witness through the real scan evaluator.  The
natural run has length `40`, strictly above the adaptive target `32`; it is
therefore consumed at its own length, pushed after the existing 24-element
prefix, and the final collapse recovers one unchanged 64-element run. -/
theorem listSortScan_long_run_no_extension_regression :
    (minrunNext scanStepNoExtensionState.minrunState).result.toNat = 32 ∧
      (countRun? scanStepNoExtensionState scanStepNoExtensionState.data 24 40).map
        (fun counted => counted.length) = some 40 ∧
      (listSortScanTraced? 1 scanStepNoExtensionState 24 40 false 64).trace.pushDepths =
        [2] ∧
      (listSortScan? 1 scanStepNoExtensionState 24 40 false 64).map
        (fun result =>
          (result.returnCode, result.fuelExhausted,
            result.state.pending.toList.map (fun run =>
              (run.base, run.len.toNat)),
            decide (result.state.data = scanStepNoExtensionSlice))) =
        some (0, false, [(0, 64)], true) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Concrete policy-merge-then-push witness through the real traced scan.  A
direct push from depth two would record depth three; the observed depth two
therefore pins the preceding strict-power merge before the unconditional
push.  Final collapse then produces the sorted three-element run. -/
theorem listSortScan_policy_merge_then_push_regression :
    (countRun? scanStepPolicyMergeState scanStepPolicyMergeState.data 2 1).map
        (fun counted => counted.length) = some 1 ∧
      (listSortScanTraced? 1 scanStepPolicyMergeState 2 1 false 3).trace.pushDepths =
        [2] ∧
      (listSortScan? 1 scanStepPolicyMergeState 2 1 false 3).map
        (fun result =>
          (result.returnCode, result.fuelExhausted,
            result.state.pending.toList.map (fun run =>
              (run.base, run.len.toNat)),
            result.state.data.entries.toList.map (fun entry =>
              (entry.key.value, entry.key.origin)))) =
        some (0, false, [(0, 3)], [(1, 1), (2, 0), (3, 2)]) := by
  decide +kernel

/-! ### From `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ListSortCorrectness` -/

private def correctnessRegressionLt : BoolComparator Nat :=
  fun left right => decide (left < right)

private def reverseKeyedDuplicateInput : ListSortInput Nat Nat :=
  ListSortInput.keyed #[(2, 20), (1, 10), (1, 11), (2, 21)]

private structure CorrectnessRegressionView where
  returnCode : Int
  fuelExhausted : Bool
  entries : List (Nat × Nat × Option Nat)
  deriving DecidableEq, Repr

private def correctnessRegressionView
    (result : ListSortImplResult (Occurrence Nat) Nat) :
    CorrectnessRegressionView :=
  { returnCode := result.returnCode
    fuelExhausted := result.fuelExhausted
    entries := result.state.data.entries.toList.map fun entry =>
      (entry.key.value, entry.key.origin, entry.value) }

/-- Exact-output witness for stable forward sorting with duplicate keys. -/
theorem listSort_forward_keyed_duplicate_exact_regression :
    (listSort? (occurrenceComparator correctnessRegressionLt) false
        reverseKeyedDuplicateInput.withOccurrenceKeys).map
        correctnessRegressionView =
      some
        { returnCode := 0
          fuelExhausted := false
          entries :=
            [(1, 1, some 10), (1, 2, some 11),
             (2, 0, some 20), (2, 3, some 21)] } := by
  decide +kernel

/-- Exact-output witness for reverse sorting with duplicate keys: key order is
descending while equal-key origins, and therefore their payloads, retain original
order. -/
theorem listSort_reverse_keyed_duplicate_exact_regression :
    (listSort? (occurrenceComparator correctnessRegressionLt) true
        reverseKeyedDuplicateInput.withOccurrenceKeys).map
        correctnessRegressionView =
      some
        { returnCode := 0
          fuelExhausted := false
          entries :=
            [(2, 0, some 20), (2, 3, some 21),
             (1, 1, some 10), (1, 2, some 11)] } := by
  decide +kernel

/-! ### From `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergeMemorySafety` -/

/-- The actual 66-element top-level execution
contains exactly one directional merge event, and it is `merge_lo`. -/
theorem listSort_mergeMemory_lo_event_regression :
    MergeMemoryRegression.directions MergeMemoryRegression.loInput = [.lo] := by
  decide +kernel

/-- The actual 65-element top-level execution
contains exactly one directional merge event, and it is `merge_hi`. -/
theorem listSort_mergeMemory_hi_event_regression :
    MergeMemoryRegression.directions MergeMemoryRegression.hiInput = [.hi] := by
  decide +kernel

/-- Repeated allocation growth.  The third
actual call frees a live heap allocation to a released snapshot and then
establishes a 258-cell heap allocation. -/
theorem listSort_mergeMemory_released_growth_regression :
    MergeMemoryRegression.growthSummaries =
      [(some .inline, .heap, 129), (none, .heap, 129),
        (some .released, .heap, 258)] := by
  decide +kernel

/-! ### PowerSort cost bridge

One large witness. It exercises the real top-level evaluator on seven ascending natural runs
separated by strict drops. The resulting adaptive formed-run partition is the concrete
counterexample showing why CPython's final-collapse tree must be compared by cost, rather than
identified with Algorithm 2's canonical tree.
-/

private def costRegressionBlock (length : Nat) :
    List (SortSliceEntry Nat Unit) :=
  (List.range length).map fun key => { key := key, value := none }

private def costRegressionRunLengths : List Nat :=
  [32, 33, 83, 36, 32, 32, 8]

private def powerSortCostRegressionInput : SortSlice Nat Unit :=
  { entries :=
      (costRegressionRunLengths.flatMap costRegressionBlock).toArray }

private def powerSortCostRegressionTrace : List PolicyEvent :=
  (listSortImplTraced? (fun left right : Nat => decide (left < right))
    false false powerSortCostRegressionInput).trace.policyEvents

private def policyBoundaryPowers (input : RunSpan) :
    List RunSpan → List Nat
  | left :: right :: rest =>
      replayBoundaryPower input left right ::
        policyBoundaryPowers input (right :: rest)
  | _ => []

private def powerSortCostRegressionScanEvents : List PolicyEvent :=
  [.formed
      { run := { base := 0, len := 32 }
        depthAfter := 1
        naturalLength := 32
        target := 32
        remainingBefore := 256 },
    .formed
      { run := { base := 32, len := 33 }
        depthAfter := 2
        naturalLength := 33
        target := 32
        remainingBefore := 224 },
    .merge
      { index := 0
        left := { base := 0, len := 32 }
        right := { base := 32, len := 33 } },
    .formed
      { run := { base := 65, len := 83 }
        depthAfter := 2
        naturalLength := 83
        target := 32
        remainingBefore := 191 },
    .merge
      { index := 0
        left := { base := 0, len := 65 }
        right := { base := 65, len := 83 } },
    .formed
      { run := { base := 148, len := 36 }
        depthAfter := 2
        naturalLength := 36
        target := 32
        remainingBefore := 108 },
    .formed
      { run := { base := 184, len := 32 }
        depthAfter := 3
        naturalLength := 32
        target := 32
        remainingBefore := 72 },
    .formed
      { run := { base := 216, len := 32 }
        depthAfter := 4
        naturalLength := 32
        target := 32
        remainingBefore := 40 },
    .formed
      { run := { base := 248, len := 8 }
        depthAfter := 5
        naturalLength := 8
        target := 32
        remainingBefore := 8 }]

private def powerSortCostRegressionCollapseEvents : List PolicyEvent :=
  [.merge
      { index := 3
        left := { base := 216, len := 32 }
        right := { base := 248, len := 8 } },
    .merge
      { index := 1
        left := { base := 148, len := 36 }
        right := { base := 184, len := 32 } },
    .merge
      { index := 1
        left := { base := 148, len := 68 }
        right := { base := 216, len := 40 } },
    .merge
      { index := 0
        left := { base := 0, len := 148 }
        right := { base := 148, len := 108 } }]

/-- Anti-regression witness for the actual 256-element
execution.  It pins the adaptive formed leaves, exact scan/collapse event
split, boundary powers, and both competing completion totals.  In particular,
the real CPython collapse costs 685 while canonical top-pair completion costs
689, so the two final trees cannot be silently identified. -/
theorem listSort_powerSort_cost_rotation_regression :
    powerSortCostRegressionInput.entries.size = 256 ∧
      (initialMergeState
        (fun left right : Nat => decide (left < right)) false
        powerSortCostRegressionInput).1.mr_e = 3 ∧
      (listSortImplTraced? (fun left right : Nat => decide (left < right))
        false false powerSortCostRegressionInput).result.map
          (fun result => (result.returnCode, result.fuelExhausted)) =
        some (0, false) ∧
      powerSortCostRegressionTrace =
        powerSortCostRegressionScanEvents ++
          powerSortCostRegressionCollapseEvents ∧
      PolicyEvent.formedLengths powerSortCostRegressionTrace =
        [32, 33, 83, 36, 32, 32, 8] ∧
      policyBoundaryPowers { base := 0, len := 256 }
          (PolicyEvent.formedSpans powerSortCostRegressionTrace) =
        [3, 2, 1, 2, 3, 4] ∧
      (replayPolicyEvents? { base := 0, len := 256 }
          powerSortCostRegressionScanEvents).map openForestLengths =
        some [148, 36, 32, 32, 8] ∧
      (replayPolicyEvents? { base := 0, len := 256 }
          powerSortCostRegressionScanEvents).map
            (fun forest => policyBoundaryPowers { base := 0, len := 256 }
              (forest.map SpannedMergeTree.span)) =
        some [1, 2, 3, 4] ∧
      PolicyEvent.logicalMergeCost powerSortCostRegressionScanEvents = 213 ∧
      PolicyEvent.logicalMergeCosts
          powerSortCostRegressionCollapseEvents = [40, 68, 108, 256] ∧
      PolicyEvent.logicalMergeCost
          powerSortCostRegressionCollapseEvents = 472 ∧
      PolicyEvent.logicalMergeCost powerSortCostRegressionTrace = 685 ∧
      topPairCompletionMergeCosts [148, 36, 32, 32, 8] =
        [40, 72, 108, 256] ∧
      topPairCompletionCost [148, 36, 32, 32, 8] = 476 ∧
      213 + 476 = 689 ∧
      213 + 472 = 685 := by
  decide +kernel

end CPythonListsort
