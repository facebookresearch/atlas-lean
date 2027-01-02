/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.FoundNewRunSafety
public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.MergeAtCorrectness

@[expose] public section

/-!
# Functional correctness of `found_new_run`

This module carries pending-run correctness and the persistent whole-entry
snapshot through the actual `foundNewRunLoop?` collapse loop.  Pending-power
writes are proved semantically inert, while every taken merge is discharged by
`mergeAt_correct`.
-/

namespace CPythonListsort

universe u v

variable {α : Type u} {ν : Type v}

/-- Semantic state facts preserved by the collapse loop.  The frame is stated
relative to the loop call state, so recursive merge frames compose directly. -/
private structure FoundNewRunSemanticPost
    (lt : BoolComparator α) (input : Array α) (source : SortSlice α ν)
    (pre : MergeState (Occurrence α) ν) (scanned : Nat)
    (result : FoundNewRunResult (Occurrence α) ν) : Prop where
  pendingRunsCorrect : PendingRunsCorrect lt input result.state scanned
  entrySnapshot : EntrySnapshotPermutation source result.state.data
  comparator : result.state.key_compare = occurrenceComparator lt
  consumedFrame : SortSlice.EqualOutsideRange pre.data result.state.data
    pre.basekeys scanned

/-- End-to-end functional certificate for one admitted `found_new_run` call. -/
structure FoundNewRunCorrectnessPost
    (lt : BoolComparator α) (input : Array α) (source : SortSlice α ν)
    (pre : MergeState (Occurrence α) ν) (scanned : Nat)
    (newRun : PendingRun)
    (result : FoundNewRunResult (Occurrence α) ν) : Prop where
  safety : FoundNewRunSafetyPost pre scanned newRun result
  pendingRunsCorrect : PendingRunsCorrect lt input result.state scanned
  entrySnapshot : EntrySnapshotPermutation source result.state.data
  comparator : result.state.key_compare = occurrenceComparator lt
  consumedFrame : SortSlice.EqualOutsideRange pre.data result.state.data
    pre.basekeys scanned

/-- Exact shape of a successful power-only update. -/
private theorem setTopPower_pending_frame {κ}
    (state after : MergeState κ ν) (power : Nat)
    (hset : setTopPower? state power = some after) :
    ∃ before top,
      state.pending.toList = before ++ [top] ∧
      after =
        { state with
          pending := state.pending.setIfInBounds (state.pending.size - 1)
            ({ top with power := some power } : PendingRun) } ∧
      after.pending.toList =
        before ++ [{ top with power := some power }] := by
  unfold setTopPower? at hset
  split at hset
  · simp at hset
  · rename_i hnonempty
    generalize hlookup : state.pending[state.pending.size - 1]? = lookup at hset
    cases lookup with
    | none => simp [hlookup] at hset
    | some top =>
        simp only [hlookup] at hset
        have hafter : after =
            { state with
              pending := state.pending.setIfInBounds (state.pending.size - 1)
                ({ top with power := some power } : PendingRun) } := by
          exact (Option.some.inj hset).symm
        have hsizePositive : 0 < state.pending.size := by
          apply Nat.pos_of_ne_zero
          intro hzero
          apply hnonempty
          rw [Array.isEmpty_iff_size_eq_zero]
          exact hzero
        rcases List.eq_nil_or_concat' state.pending.toList with hempty |
            ⟨before, last, hsplit⟩
        · have hsizeZero : state.pending.size = 0 := by
            simpa using congrArg List.length hempty
          omega
        · have hsize : state.pending.size = before.length + 1 := by
            have hlength := congrArg List.length hsplit
            simpa using hlength
          have hlastLookup :
              state.pending[state.pending.size - 1]? = some last := by
            rw [← Array.getElem?_toList, hsplit, hsize]
            simp
          have hlast : last = top := by
            rw [hlookup] at hlastLookup
            exact (Option.some.inj hlastLookup).symm
          subst last
          refine ⟨before, top, hsplit, hafter, ?_⟩
          subst after
          rw [Array.toList_setIfInBounds, hsplit, hsize]
          simp

/-- Stored powers do not participate in the interval-cover invariant. -/
private theorem PendingRunsCover.replace_last_power
    {cursor limit : Nat} {before : List PendingRun} {top : PendingRun}
    {power : Nat}
    (h : PendingRunsCover cursor limit (before ++ [top])) :
    PendingRunsCover cursor limit
      (before ++ [{ top with power := some power }]) := by
  induction before generalizing cursor with
  | nil => simpa [PendingRunsCover, PendingRun.endIndex] using h
  | cons head before ih =>
      simp only [List.cons_append, PendingRunsCover] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2⟩

/-- Writing only the top run's power preserves all semantic correctness facts
used by the scan proof. -/
private theorem setTopPower_preserves_semantics
    {lt : BoolComparator α} {input : Array α} {source : SortSlice α ν}
    {state after : MergeState (Occurrence α) ν} {scanned power : Nat}
    (hset : setTopPower? state power = some after)
    (hcorrect : PendingRunsCorrect lt input state scanned)
    (hsnapshot : EntrySnapshotPermutation source state.data)
    (hcompare : state.key_compare = occurrenceComparator lt) :
    PendingRunsCorrect lt input after scanned ∧
      EntrySnapshotPermutation source after.data ∧
      after.key_compare = occurrenceComparator lt ∧
      SortSlice.EqualOutsideRange state.data after.data state.basekeys scanned := by
  rcases setTopPower_pending_frame state after power hset with
    ⟨before, top, hbefore, hafter, hafterPending⟩
  have hpendingKeys : pendingOccurrenceKeys after = pendingOccurrenceKeys state := by
    rw [pendingOccurrenceKeys_single_decomposition hafterPending,
      pendingOccurrenceKeys_single_decomposition hbefore, hafter]
    rfl
  subst after
  refine ⟨?_, hsnapshot, hcompare,
    SortSlice.EqualOutsideRange.refl state.data state.basekeys scanned⟩
  rcases hcorrect with ⟨hlayout, hsorted, hstable⟩
  rcases hlayout with ⟨hnonnegative, hbound, hscanned, hcover⟩
  rw [hbefore] at hcover hsorted
  refine ⟨⟨hnonnegative, hbound, hscanned, ?_⟩, ?_, ?_⟩
  · rw [hafterPending]
    exact hcover.replace_last_power
  · intro run hrun
    rw [hafterPending] at hrun
    simp only [List.mem_append, List.mem_singleton] at hrun hsorted
    rcases hrun with hrun | rfl
    · exact hsorted run (Or.inl hrun)
    · exact hsorted top (Or.inr rfl)
  · rw [hpendingKeys]
    exact hstable

/-- The precise portion of `mergeAt_correct` consumed by the loop induction.
Keeping it as a parameter lets the recursion expose that every taken merge,
and only a taken merge, invokes the full correctness theorem. -/
private def MergeAtCorrectnessProvider
    (lt : BoolComparator α) (input : Array α) (source : SortSlice α ν)
    (scanned : Nat) : Prop :=
  ∀ (pre : MergeState (Occurrence α) ν) (i : Nat),
    PendingRunsCorrect lt input pre scanned →
    EntrySnapshotPermutation source pre.data →
    pre.key_compare = occurrenceComparator lt →
    pre.listlen.toNat ≤ PY_LIST_MAX →
    (i + 2 = pre.pending.size ∨ i + 3 = pre.pending.size) →
    TempStorageInv pre.a pre.alloced →
    pre.a.Live →
    SortSlice.ValuesModeInvariant pre.a.hasValues pre.data →
    ∃ merged,
      MergeAtSafetyPost pre scanned i (mergeAtTraced? pre i) merged ∧
        PendingRunsCorrect lt input merged.state scanned ∧
        EntrySnapshotPermutation source merged.state.data ∧
        merged.state.key_compare = occurrenceComparator lt ∧
        SortSlice.EqualOutsideRange pre.data merged.state.data
          pre.basekeys scanned

private theorem FoundNewRunResult.success_of_eq_some {κ}
    {returned result : FoundNewRunResult κ ν} (heq : some returned = some result)
    (hcode : result.returnCode = 0) (hfuel : result.fuelExhausted = false) :
    returned.returnCode = 0 ∧ !returned.fuelExhausted := by
  rw [Option.some.inj heq]
  exact ⟨hcode, by simp [hfuel]⟩

/-- Successful, non-exhausted executions of the real collapse loop preserve
the semantic scan invariants. -/
private theorem foundNewRunLoop_preserves_semantics
    {lt : BoolComparator α} {input : Array α} {source : SortSlice α ν}
    {scanned : Nat}
    (mergeCorrect : MergeAtCorrectnessProvider lt input source scanned)
    (fuel : Nat) (state : MergeState (Occurrence α) ν) (power : Nat)
    (result : FoundNewRunResult (Occurrence α) ν)
    (hloop : foundNewRunLoop? fuel state power = some result)
    (hcode : result.returnCode = 0)
    (hresultFuel : result.fuelExhausted = false)
    (hcorrect : PendingRunsCorrect lt input state scanned)
    (hsnapshot : EntrySnapshotPermutation source state.data)
    (hcompare : state.key_compare = occurrenceComparator lt)
    (hmax : state.listlen.toNat ≤ PY_LIST_MAX)
    (hInv : TempStorageInv state.a state.alloced)
    (hLive : state.a.Live)
    (hMode : SortSlice.ValuesModeInvariant state.a.hasValues state.data) :
    FoundNewRunSemanticPost lt input source state scanned result := by
  induction fuel generalizing state result with
  | zero =>
      rw [foundNewRunLoop?] at hloop
      have hsuccess := FoundNewRunResult.success_of_eq_some hloop hcode hresultFuel
      simp at hsuccess
  | succ remaining ih =>
      have finishPowerWrite {after} (hset : setTopPower? state power = some after)
          (hfinish : some (FoundNewRunResult.mk after 0 false) = some result) :
          FoundNewRunSemanticPost lt input source state scanned result := by
        cases Option.some.inj hfinish
        obtain ⟨hc, hs, hcmp, hframe⟩ :=
          setTopPower_preserves_semantics hset hcorrect hsnapshot hcompare
        exact ⟨hc, hs, hcmp, hframe⟩
      simp only [foundNewRunLoop?, foundNewRunSuccess_eq] at hloop
      split at hloop
      case isFalse =>
        split at hloop
        · contradiction
        · exact finishPowerWrite ‹_› hloop
      rename_i hmany
      -- A merge requires a preceding run with a strictly greater stored power.
      split at hloop
      · contradiction
      split at hloop
      · contradiction
      split at hloop
      case isFalse =>
        split at hloop
        · contradiction
        · exact finishPowerWrite ‹_› hloop
      split at hloop
      · contradiction
      rename_i merged hmerge
      split at hloop
      case isFalse hfailure =>
        exact (hfailure (FoundNewRunResult.success_of_eq_some hloop hcode hresultFuel)).elim
      obtain ⟨certified, hsafety, hmergedCorrect, hmergedSnapshot, hmergedCompare, hmergedFrame⟩ :=
        mergeCorrect state (state.pending.size - 2) hcorrect hsnapshot hcompare hmax
          (Or.inl (Nat.sub_add_cancel hmany)) hInv hLive hMode
      have hcertifiedRaw : mergeAt? state (state.pending.size - 2) = some certified :=
        hsafety.exactErasure.symm.trans hsafety.resultEq
      have hcertified := Option.some.inj (hcertifiedRaw.symm.trans hmerge)
      subst certified
      have hmergedMax : merged.state.listlen.toNat ≤ PY_LIST_MAX := by
        simpa [hsafety.stableFrame.listlen] using hmax
      have hrecursive := ih merged.state result hloop hcode hresultFuel hmergedCorrect
        hmergedSnapshot hmergedCompare hmergedMax hsafety.tempInvariant hsafety.tempLive
        hsafety.valuesMode
      have hrecursiveFrame := hrecursive.consumedFrame
      rw [hsafety.stableFrame.basekeys] at hrecursiveFrame
      exact { hrecursive with consumedFrame := hmergedFrame.trans hrecursiveFrame }

/-- The outer empty-stack, assertion-guard, and powerloop branches reduce the
complete evaluator to the semantic loop theorem on every successful ordinary
return. -/
private theorem foundNewRun_preserves_semantics
    {lt : BoolComparator α} {input : Array α} {source : SortSlice α ν}
    {scanned : Nat}
    (mergeCorrect : MergeAtCorrectnessProvider lt input source scanned)
    (state : MergeState (Occurrence α) ν) (n2 : Nat)
    (result : FoundNewRunResult (Occurrence α) ν)
    (hraw : foundNewRun? state n2 = some result)
    (hcode : result.returnCode = 0)
    (hresultFuel : result.fuelExhausted = false)
    (hcorrect : PendingRunsCorrect lt input state scanned)
    (hsnapshot : EntrySnapshotPermutation source state.data)
    (hcompare : state.key_compare = occurrenceComparator lt)
    (hmax : state.listlen.toNat ≤ PY_LIST_MAX)
    (hInv : TempStorageInv state.a state.alloced)
    (hLive : state.a.Live)
    (hMode : SortSlice.ValuesModeInvariant state.a.hasValues state.data) :
    FoundNewRunSemanticPost lt input source state scanned result := by
  unfold foundNewRun? at hraw
  split at hraw
  · simp only [foundNewRunSuccess_eq] at hraw
    injection hraw with hresult
    subst result
    exact
      { pendingRunsCorrect := hcorrect
        entrySnapshot := hsnapshot
        comparator := hcompare
        consumedFrame :=
          SortSlice.EqualOutsideRange.refl state.data state.basekeys scanned }
  · split at hraw
    · contradiction
    · split at hraw
      · dsimp only at hraw
        split at hraw
        · have hsuccess := FoundNewRunResult.success_of_eq_some hraw hcode hresultFuel
          simp at hsuccess
        · exact foundNewRunLoop_preserves_semantics mergeCorrect
            state.pending.size state _ result hraw hcode hresultFuel
            hcorrect hsnapshot hcompare hmax hInv hLive hMode
      · contradiction

/-- Assembly of the existing safety theorem with the semantic preservation
proof, parameterized only until the concrete `mergeAt_correct` theorem is
installed below. -/
private theorem foundNewRun_correct_of_provider
    {lt : BoolComparator α} (input : Array α) (source : SortSlice α ν)
    (state : MergeState (Occurrence α) ν) (scanned : Nat)
    (newRun : PendingRun)
    (mergeCorrect : MergeAtCorrectnessProvider lt input source scanned)
    (hcorrect : PendingRunsCorrect lt input state scanned)
    (hsnapshot : EntrySnapshotPermutation source state.data)
    (hcompare : state.key_compare = occurrenceComparator lt)
    (hmax : state.listlen.toNat ≤ PY_LIST_MAX)
    (hpowered : PoweredPrefix state)
    (hnewBase : newRun.base = state.basekeys + scanned)
    (hnewNonnegative : newRun.len.Nonnegative)
    (hnewPositive : 0 < newRun.len.toNat)
    (hnewWithin : scanned + newRun.len.toNat ≤ state.listlen.toNat)
    (hInv : TempStorageInv state.a state.alloced)
    (hLive : state.a.Live)
    (hMode : SortSlice.ValuesModeInvariant state.a.hasValues state.data) :
    ∃ result, FoundNewRunCorrectnessPost lt input source state scanned newRun
      result := by
  rcases foundNewRun_safe state scanned newRun hmax hcorrect.layout hpowered
      hnewBase hnewNonnegative hnewPositive hnewWithin hInv hLive hMode with
    ⟨result, hsafety⟩
  have hraw : foundNewRun? state newRun.len.toNat = some result :=
    hsafety.exactErasure.symm.trans hsafety.resultEq
  have hsemantic := foundNewRun_preserves_semantics mergeCorrect state
    newRun.len.toNat result hraw hsafety.returnCode hsafety.resultFuel hcorrect
    hsnapshot hcompare hmax hInv hLive hMode
  exact
    ⟨result,
      { safety := hsafety
        pendingRunsCorrect := hsemantic.pendingRunsCorrect
        entrySnapshot := hsemantic.entrySnapshot
        comparator := hsemantic.comparator
        consumedFrame := hsemantic.consumedFrame }⟩

/-- End-to-end functional correctness of `found_new_run`, including every
strict-power merge taken by its real collapse loop. -/
theorem foundNewRun_correct
    {lt : BoolComparator α} (horder : BoolStrictWeakOrder lt)
    (input : Array α) (source : SortSlice α ν)
    (state : MergeState (Occurrence α) ν) (scanned : Nat)
    (newRun : PendingRun)
    (hcorrect : PendingRunsCorrect lt input state scanned)
    (hsnapshot : EntrySnapshotPermutation source state.data)
    (hcompare : state.key_compare = occurrenceComparator lt)
    (hmax : state.listlen.toNat ≤ PY_LIST_MAX)
    (hpowered : PoweredPrefix state)
    (hnewBase : newRun.base = state.basekeys + scanned)
    (hnewNonnegative : newRun.len.Nonnegative)
    (hnewPositive : 0 < newRun.len.toNat)
    (hnewWithin : scanned + newRun.len.toNat ≤ state.listlen.toNat)
    (hInv : TempStorageInv state.a state.alloced)
    (hLive : state.a.Live)
    (hMode : SortSlice.ValuesModeInvariant state.a.hasValues state.data) :
    ∃ result,
      FoundNewRunCorrectnessPost lt input source state scanned newRun result := by
  have hmerge : MergeAtCorrectnessProvider lt input source scanned := by
    intro pre i hpreCorrect hpreSnapshot hpreCompare hpreMax hposition
      hpreInv hpreLive hpreMode
    rcases mergeAt_correct horder input source pre scanned i hpreCorrect
        hpreSnapshot hpreCompare hpreMax hposition hpreInv hpreLive hpreMode with
      ⟨merged, hmerged⟩
    exact
      ⟨merged, hmerged.safety, hmerged.pendingRunsCorrect,
        hmerged.entrySnapshot, hmerged.comparator, hmerged.consumedFrame⟩
  exact foundNewRun_correct_of_provider input source state scanned newRun hmerge
    hcorrect hsnapshot hcompare hmax hpowered hnewBase hnewNonnegative
    hnewPositive hnewWithin hInv hLive hMode

end CPythonListsort
