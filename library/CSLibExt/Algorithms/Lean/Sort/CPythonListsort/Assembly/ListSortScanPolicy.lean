/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortMergePolicy

@[expose] public section

namespace CPythonListsort

universe u v
variable {κ : Type u} {ν : Type v}

/-- A successful prefix emitting no policy events preserves the replay of its
selected continuation, including the reached-collapse certificate. -/
private theorem StrongPolicyTraceReplaySplit.through_bind
    {input : RunSpan} {forest : List SpannedMergeTree}
    {reverse : Bool} {inputSize : Nat} {α : Type (max u v)}
    {before : TraceResult α} {next : α → TraceResult (ListSortImplResult κ ν)}
    {value : α} (hResult : before.result = some value)
    (hNil : before.trace.policyEvents = [])
    (hAfter : StrongPolicyTraceReplaySplit input forest reverse inputSize (next value)) :
    StrongPolicyTraceReplaySplit input forest reverse inputSize (before.bind next) := by
  apply hAfter.of_policyEvents_eq_and_reached
  · simp only [TraceResult.policyEvents_bind, hResult, hNil, List.nil_append]
  · intro openState collapsed hReached
    exact ListSortScanReachedCollapse.through_bind before next value hResult hReached

/-- When `remaining ≠ 0` and the run count of the `remaining` slots starting at
`lo` returns `counted`, a strong replay split for the continuation
`listSortAfterCountTraced?` on `counted`, whose recursive callback is
`fun nextState nextLo nextRemaining =>
listSortScanTraced? fuel nextState nextLo nextRemaining reverse inputSize`,
gives the strong scan postcondition at fuel `fuel + 1`. -/
private theorem listSortScanStrongPost_succ_of_afterCount (input : RunSpan)
    (forest : List SpannedMergeTree) (fuel : Nat) (state : MergeState κ ν)
    (lo remaining : Nat) (reverse : Bool) (inputSize : Nat)
    (counted : CountRunResult κ ν) (hRemaining : remaining ≠ 0)
    (hCount : (countRunTraced? state state.data (Int.ofNat lo) remaining).result =
      some counted)
    (hAfter : StrongPolicyTraceReplaySplit input forest reverse inputSize
      (listSortAfterCountTraced?
        (fun nextState nextLo nextRemaining =>
          listSortScanTraced? fuel nextState nextLo nextRemaining reverse inputSize)
        state lo remaining reverse inputSize counted)) :
    ListSortScanStrongPost input forest (fuel + 1) state lo remaining reverse
      inputSize := by
  unfold ListSortScanStrongPost
  simp only [listSortScanTraced?, hRemaining, ↓reduceIte]
  exact StrongPolicyTraceReplaySplit.through_bind hCount
    (countRunTraced_policyEvents_eq_nil _ _ _ _) hAfter

theorem listSortScan_policyReplay_core :
    ∀ (fuel : Nat) (state : MergeState κ ν) (lo scanned remaining : Nat)
      (reverse : Bool) (inputSize : Nat) (lt : BoolComparator κ)
      (hasKeyfunc : Bool) (input : RunSpan)
      (forest : List SpannedMergeTree),
      ListSortScanInvariant lt hasKeyfunc inputSize state lo scanned remaining →
      remaining ≤ fuel →
      input.base = 0 →
      input.len = inputSize →
      PolicyForestMatches forest state →
      ScanPowerForestInv input forest state →
      ListSortScanStrongPost input forest fuel state lo remaining reverse
        inputSize := by
  intro fuel
  induction fuel with
  | zero =>
      intro state lo scanned remaining reverse inputSize lt hasKeyfunc input
        forest hInv hFuel hInputBase hInputLength hmatch hpowerInv
      have hRemaining : remaining = 0 := by omega
      subst remaining
      exact listSortScan_policyReplay_terminal input forest 0 state lo scanned
        reverse inputSize lt hasKeyfunc hInputLength hmatch hpowerInv hInv
  | succ fuel ih =>
      intro state lo scanned remaining reverse inputSize lt hasKeyfunc input
        forest hInv hFuel hInputBase hInputLength hmatch hpowerInv
      by_cases hRemaining : remaining = 0
      · subst remaining
        exact listSortScan_policyReplay_terminal input forest (fuel + 1) state
          lo scanned reverse inputSize lt hasKeyfunc hInputLength hmatch
          hpowerInv hInv
      · have hRemainingPositive : 0 < remaining := Nat.pos_of_ne_zero hRemaining
        have hRecurse : ∀ (runLength : Nat) (found : FoundNewRunResult κ ν)
            (middleForest : List SpannedMergeTree),
            let newRun : PendingRun :=
              { base := lo, len := BitVec.ofNat 64 runLength, power := none }
            0 < runLength →
            ListSortScanInvariant lt hasKeyfunc inputSize
              (pushPendingRun found.state newRun) (lo + runLength)
              (scanned + runLength) (remaining - runLength) →
            PolicyForestMatches middleForest found.state →
            ScanPowerForestInv input
              (middleForest ++ [SpannedMergeTree.leaf (RunSpan.ofPendingRun newRun)])
              (pushPendingRun found.state newRun) →
            ListSortScanStrongPost input
              (middleForest ++ [SpannedMergeTree.leaf (RunSpan.ofPendingRun newRun)])
              fuel (pushPendingRun found.state newRun) (lo + runLength)
              (remaining - runLength) reverse inputSize := by
          intro runLength found middleForest newRun hRunPositive hNextInv
            hMiddleMatch hPushedPower
          have hPushedMatch : PolicyForestMatches
              (middleForest ++
                [SpannedMergeTree.leaf (RunSpan.ofPendingRun newRun)])
              (pushPendingRun found.state newRun) := by
            unfold PolicyForestMatches at hMiddleMatch ⊢
            simp only [pushPendingRun, Array.toList_push,
              List.map_append, List.map_singleton,
              SpannedMergeTree.leaf]
            rw [hMiddleMatch]
          exact ih
            (state := pushPendingRun found.state newRun)
            (lo := lo + runLength) (scanned := scanned + runLength)
            (remaining := remaining - runLength) (reverse := reverse)
            (inputSize := inputSize) (lt := lt)
            (hasKeyfunc := hasKeyfunc) (input := input)
            (forest := middleForest ++
              [SpannedMergeTree.leaf (RunSpan.ofPendingRun newRun)])
            hNextInv (by omega) hInputBase hInputLength hPushedMatch
            hPushedPower
        have hLo : lo = scanned := by
          have hCursor := hInv.cursor
          rw [hInv.basekeys] at hCursor
          omega
        have hRemainingInput : remaining ≤ inputSize := by
          have := hInv.partition
          omega
        have hRange : SortSlice.RangeInBounds state.data (Int.ofNat lo)
            remaining := by
          constructor
          · exact Int.natCast_nonneg lo
          · rw [hInv.dataExtent]
            have hNat : lo + remaining ≤ inputSize := by
              have := hInv.partition
              omega
            simpa only [Int.ofNat_eq_natCast, Nat.cast_add] using
              (Int.ofNat_le.mpr hNat)
        have hRemainingSsize : remaining ≤ PY_SSIZE_T_MAX := by
          have hMaxLe : PY_LIST_MAX ≤ PY_SSIZE_T_MAX := by
            norm_num [PY_LIST_MAX, PY_SSIZE_T_MAX, PY_OBJECT_PTR_BYTES]
          exact hRemainingInput.trans (hInv.inputSizeMax.trans hMaxLe)
        rcases countRun_safe state state.data (Int.ofNat lo) remaining hRange
            hRemainingPositive hRemainingSsize hInv.valuesMode with
          ⟨counted, hCounted⟩
        let countedState : MergeState κ ν := { state with data := counted.slice }
        rcases hInv.adaptive hRemainingPositive with ⟨calls, hAdaptive⟩
        have hAdaptiveCounted : AdaptiveMinrunScanInvariant
            countedState.listlen calls scanned countedState.minrunState := by
          simpa [countedState, MergeState.minrunState] using hAdaptive
        have hActive : scanned < countedState.listlen.toNat := by
          simp only [countedState]
          rw [hInv.listlen]
          have := hInv.partition
          omega
        have hStep := adaptiveMinrun_step_facts hAdaptiveCounted hActive
        let nextMinrun := minrunNext countedState.minrunState
        let installed := installMinrunState countedState nextMinrun.state
        let target := nextMinrun.result.toNat
        have hTargetPositive : 1 ≤ target := by
          simpa [target, nextMinrun] using hStep.targetPositive
        have hTargetMax : target ≤ MAX_MINRUN.toNat := by
          simpa [target, nextMinrun] using hStep.targetMax
        -- Both a natural run and a binarysort extension keep the same policy
        -- frame. Only the slice and the length consumed by the push can differ.
        have hReplayRun (slice : SortSlice κ ν) (runLength : Nat)
            (hSize : slice.entries.size = state.data.entries.size)
            (hMode : SortSlice.ValuesModeInvariant state.a.hasValues slice)
            (hBounds : 0 < runLength ∧ runLength ≤ remaining)
            (hBranch : (counted.length < target ∧ runLength = min remaining target) ∨
              (target ≤ counted.length ∧ runLength = counted.length)) :
            StrongPolicyTraceReplaySplit input forest reverse inputSize
              (listSortAfterExtensionTraced?
                (fun nextState nextLo nextRemaining =>
                  listSortScanTraced? fuel nextState nextLo nextRemaining reverse inputSize)
                lo remaining reverse inputSize counted.length target
                ({ installed with data := slice }, runLength, false)) := by
          let current := { installed with data := slice }
          have hLayout := pendingLayout_of_policy_frame state current scanned
            hInv.pendingLayout rfl rfl hSize rfl
          have hPowered := poweredPrefix_of_policy_frame state current
            hInv.poweredPrefix rfl rfl rfl
          have hPower := scanPowerForestInv_of_policy_frame input forest state current
            hpowerInv rfl rfl rfl
          have hPartition := hInv.partition.trans hInv.listlen.symm
          have hWithin : scanned + runLength ≤ state.listlen.toNat :=
            (Nat.add_le_add (Nat.le_refl scanned) hBounds.2).trans hPartition.le
          have hAdaptiveAfter : 0 < remaining - runLength →
              ∃ nextCalls, AdaptiveMinrunScanInvariant current.listlen
                nextCalls (scanned + runLength) current.minrunState := by
            intro hStillActive
            have hTargetConsumed : target ≤ runLength := by
              rcases hBranch with ⟨_, hLength⟩ | ⟨hTarget, hLength⟩ <;> omega
            exact ⟨calls + 1, hAdaptiveCounted.advance hActive hTargetConsumed hWithin⟩
          refine listSortAfterExtension_policyReplay input forest _ current lo scanned
            remaining runLength counted.length target reverse inputSize
            (hInputBase.trans hInv.basekeys.symm) (hInputLength.trans hInv.listlen.symm)
            hmatch (hInv.listlen.le.trans hInv.inputSizeMax) hLayout hPowered hPower
            hInv.cursor hPartition hBounds.1 hWithin hBounds.2 hCounted.lengthBounds.1
            hCounted.lengthBounds.2 hTargetPositive hBranch hInv.tempInvariant hInv.tempLive
            hMode ?_
          intro found middleForest newRun hFound hMiddleMatch hPushedPower
          have hNextInv := listSortScanInvariant_after_push lt hasKeyfunc inputSize
            current lo scanned remaining runLength found hInv.inputSizeLower hInv.inputSizeMax
            hInv.listlen hInv.listlenNonnegative hInv.basekeys (hSize.trans hInv.dataExtent)
            hInv.cursor hInv.partition hBounds.2 hInv.physicalSlotsBound hInv.hasValues
            hInv.comparator hAdaptiveAfter hFound
          exact hRecurse runLength found middleForest hBounds.1 hNextInv hMiddleMatch hPushedPower
        have hCountedMax := hCounted.lengthBounds.2.trans (hRemainingInput.trans hInv.inputSizeMax)
        have hSignedCompare := pySSize_slt_eq_nat_lt
          (BitVec.ofNat 64 counted.length : PySSize) nextMinrun.result
          (listSizeWord_nonnegative hCountedMax)
          (pySSize_nonnegative_of_toNat_le_maxMinrun _ hTargetMax)
        have hCountedValid :
            ¬(counted.length = 0 ∨ remaining < counted.length) := by
          rintro (hzero | htooLong)
          · have hpositive := hCounted.lengthBounds.1
            rw [hzero] at hpositive
            omega
          · exact (Nat.not_lt_of_ge hCounted.lengthBounds.2) htooLong
        apply listSortScanStrongPost_succ_of_afterCount input forest fuel state
          lo remaining reverse inputSize counted hRemaining hCounted.resultEq
        simp only [listSortAfterCountTraced?, hCounted.resultFuel, Bool.false_eq_true,
          hCountedValid, ↓reduceIte]
        rw [hSignedCompare, listSizeWord_toNat hCountedMax]
        simp only [decide_eq_true_eq]
        by_cases hExtend : counted.length < target
        · rw [ite_eq_left hExtend]
          let force := min remaining target
          have hForcePositive : 1 ≤ force := le_min hRemainingPositive hTargetPositive
          have hForceRemaining : force ≤ remaining := min_le_left _ _
          have hForceMax : force ≤ MAX_MINRUN.toNat := (min_le_right _ _).trans hTargetMax
          have hRunForce : counted.length ≤ force := le_min hCounted.lengthBounds.2 hExtend.le
          have hInstalledRange : SortSlice.RangeInBounds installed.data
              (Int.ofNat lo) force := by
            constructor
            · exact Int.natCast_nonneg lo
            · have hFullRange : SortSlice.RangeInBounds installed.data
                  (Int.ofNat lo) remaining :=
                hRange.of_size_eq hCounted.sizeEq
              have hEnd := hFullRange.2
              have hCast : Int.ofNat force ≤ Int.ofNat remaining :=
                Int.ofNat_le.mpr hForceRemaining
              omega
          rcases binarysort_safe installed installed.data (Int.ofNat lo) force
              counted.length hForcePositive hRunForce hForceMax
              hInstalledRange hCounted.valuesMode with ⟨sorted, hSorted⟩
          refine StrongPolicyTraceReplaySplit.through_bind hSorted.resultEq
            (binarysortTraced_policyEvents_eq_nil _ _ _ _ _) ?_
          rw [hSorted.resultFuel]
          exact hReplayRun sorted.slice force (hSorted.sizeEq.trans hCounted.sizeEq)
            hSorted.valuesMode ⟨hForcePositive, hForceRemaining⟩ (Or.inl ⟨hExtend, rfl⟩)
        · rw [ite_eq_right hExtend]
          exact hReplayRun counted.slice counted.length hCounted.sizeEq hCounted.valuesMode
            hCounted.lengthBounds (Or.inr ⟨Nat.le_of_not_lt hExtend, rfl⟩)

end CPythonListsort
