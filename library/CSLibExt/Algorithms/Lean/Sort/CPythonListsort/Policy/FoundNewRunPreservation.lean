/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Policy.BoundaryPowerGeometry
public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Policy.MergeTopPowerPreservation
public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Equivalence.PowerloopResults
public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.FoundNewRun
public import Mathlib

@[expose] public section

/-!
# Policy preservation across `found_new_run`

The theorem in this file is intentionally conditional on a successful,
non-fuel-exhausted transcription result.  Fuel adequacy and the safety of the
delegated merges belong to the separate assembly theorem.
-/

namespace CPythonListsort

universe u v

variable {κ : Type u} {ν : Type v}

/-- A final run in the list view gives the stack size and the top array read. -/
private theorem pending_top_of_split
    {state : MergeState κ ν} {before : List PendingRun} {top : PendingRun}
    (hsplit : state.pending.toList = before ++ [top]) :
    state.pending.size = before.length + 1 ∧ state.pending.isEmpty = false ∧
      state.pending[state.pending.size - 1]? = some top := by
  have hsize : state.pending.size = before.length + 1 := by
    simpa using congrArg List.length hsplit
  refine ⟨hsize, ?_, ?_⟩
  · simp [Array.isEmpty, hsize]
  · rw [← Array.getElem?_toList, hsplit, hsize]
    simp

/-- Expose the top pair and its stored boundary power from successive stack splits. -/
private theorem PoweredPrefix.top_pair_of_split
    {state : MergeState κ ν} {before older : List PendingRun} {top preceding : PendingRun}
    (h : PoweredPrefix state) (hsplit : state.pending.toList = before ++ [top])
    (hbefore : before = older ++ [preceding]) :
    state.pending.toList = older ++ [preceding, top] ∧
      preceding.power = some (pendingBoundaryPower state.basekeys state.listlen preceding top) := by
  have hpair : state.pending.toList = older ++ [preceding, top] := by
    simpa [hbefore, List.append_assoc] using hsplit
  exact ⟨hpair, h.boundary_power hpair⟩

/-- `setTopPower?` changes only the final pending-run record. -/
private theorem setTopPower_pending_frame
    (state state' : MergeState κ ν) (power : Nat)
    (before : List PendingRun) (top : PendingRun)
    (hsplit : state.pending.toList = before ++ [top])
    (hset : setTopPower? state power = some state') :
    state'.pending.toList =
        before ++ [{ top with power := some power }] ∧
      state'.listlen = state.listlen ∧
      state'.basekeys = state.basekeys ∧
      state'.data.entries.size = state.data.entries.size := by
  obtain ⟨hsize, hnonempty, hlookup⟩ := pending_top_of_split hsplit
  simp only [setTopPower?, hnonempty, Bool.false_eq_true, ite_false, hlookup] at hset
  injection hset with hstate'
  subst state'
  refine ⟨?_, rfl, rfl, rfl⟩
  rw [Array.toList_setIfInBounds, hsplit, hsize]
  simp

/-- Changing only the stored power of the final run does not disturb an exact
interval cover. -/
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

/-- Replacing the last physical run's stored power by its boundary against a
prospective run establishes exact labels on the virtual post-push list. -/
private theorem ExactBoundaryPowers.set_last_and_append
    {basekeys : Nat} {listlen : PySSize}
    {before : List PendingRun} {top newRun : PendingRun} {power : Nat}
    (hexact : ExactBoundaryPowers basekeys listlen (before ++ [top]))
    (hpower : power = pendingBoundaryPower basekeys listlen top newRun) :
    ExactBoundaryPowers basekeys listlen
      (before ++ [{ top with power := some power }, newRun]) := by
  induction before with
  | nil =>
      simp only [List.nil_append, ExactBoundaryPowers]
      refine ⟨?_, trivial⟩
      simp [hpower, pendingBoundaryPower]
  | cons head before ih =>
      cases before <;> exact ⟨hexact.1, ih hexact.2⟩

/-- Append a newly initialized greatest label to an increasing initialized
power list. -/
private theorem IncreasingPendingPowers.append_of_upper
    {runs : List PendingRun} {top : PendingRun} {power : Nat}
    (h : IncreasingPendingPowers runs)
    (hrange : 1 ≤ power ∧ power ≤ 60)
    (hupper : ∀ run ∈ runs, ∀ candidate,
      run.power = some candidate → candidate < power) :
    IncreasingPendingPowers
      (runs ++ [{ top with power := some power }]) := by
  rcases h with ⟨powers, hmap, hpowersRange, hstrict⟩
  refine ⟨powers ++ [power], ?_, ?_, ?_⟩
  · simp only [List.map_append, List.map_singleton]
    rw [hmap]
  · intro candidate hcandidate
    simp only [List.mem_append, List.mem_singleton] at hcandidate
    rcases hcandidate with hcandidate | rfl
    · exact hpowersRange candidate hcandidate
    · exact hrange
  · rw [List.pairwise_append]
    refine ⟨hstrict, by simp, ?_⟩
    intro candidate hcandidate last hlast
    simp only [List.mem_singleton] at hlast
    subst last
    have hsomeMem : some candidate ∈ runs.map PendingRun.power := by
      rw [hmap]
      exact List.mem_map.mpr ⟨candidate, hcandidate, rfl⟩
    rcases List.mem_map.mp hsomeMem with ⟨run, hrun, hrunPower⟩
    exact hupper run hrun candidate hrunPower

/-- Every run in a valid pending cover starts strictly before its limit. -/
private theorem PendingRunsCover.member_base_lt_limit
    {cursor limit : Nat} {runs : List PendingRun} {run : PendingRun}
    (hcover : PendingRunsCover cursor limit runs) (hrun : run ∈ runs) :
    run.base < limit := by
  rcases hcover.member_spec hrun with ⟨_, _, hpositive, hend⟩
  simp only [PendingRun.endIndex] at hend
  omega

/-- A prospective adjacent run cannot already occur in the covered pending
prefix.  This remains true after power-only updates. -/
private theorem newRun_not_mem_of_layout
    {state : MergeState κ ν} {scanned : Nat} {newRun : PendingRun}
    (hlayout : PendingLayout state scanned)
    (hnewBase : newRun.base = state.basekeys + scanned) :
    newRun ∉ state.pending.toList := by
  intro hmem
  have hlt := hlayout.2.2.2.member_base_lt_limit hmem
  rw [hnewBase] at hlt
  omega

/-- Once the strict merge guard is false, writing the fixed prospective
boundary power on the surviving top establishes the complete pre-push policy
postcondition. -/
private theorem setTopPower_establishes_ready
    (state state' : MergeState κ ν) (scanned : Nat)
    (before : List PendingRun) (top newRun : PendingRun) (power : Nat)
    (hmax : state.listlen.toNat ≤ PY_LIST_MAX)
    (hlayout : PendingLayout state scanned)
    (hpowered : PoweredPrefix state)
    (hsplit : state.pending.toList = before ++ [top])
    (hnewBase : newRun.base = state.basekeys + scanned)
    (hnewNonnegative : newRun.len.Nonnegative)
    (hnewPositive : 0 < newRun.len.toNat)
    (hnewWithin : scanned + newRun.len.toNat ≤ state.listlen.toNat)
    (hpower : power =
      pendingBoundaryPower state.basekeys state.listlen top newRun)
    (hpowerRange : 1 ≤ power ∧ power ≤ 60)
    (hstop : before = [] ∨
      ∃ older preceding precedingPower,
        before = older ++ [preceding] ∧
          preceding.power = some precedingPower ∧
          ¬ power < precedingPower)
    (hset : setTopPower? state power = some state') :
    ReadyToPush state' scanned newRun := by
  rcases setTopPower_pending_frame state state' power before top hsplit hset with
    ⟨hresultPending, hlistlen, hbasekeys, hdataSize⟩
  have hcover := hlayout.2.2.2
  rw [hsplit] at hcover
  have hresultLayout : PendingLayout state' scanned := by
    rw [PendingLayout, hbasekeys, hlistlen, hdataSize, hresultPending]
    exact ⟨hlayout.1, hlayout.2.1, hlayout.2.2.1, hcover.replace_last_power⟩
  have hincreasingBefore : IncreasingPendingPowers before :=
    hpowered.increasing_of_eq_snoc hsplit
  have hupper : ∀ run ∈ before, ∀ candidate,
      run.power = some candidate → candidate < power := by
    rcases hstop with hbeforeEmpty |
        ⟨older, preceding, precedingPower, hbefore, hprecedingPower,
          hnotGuard⟩
    · subst before
      simp
    · obtain ⟨hpair, hstoredExact⟩ := hpowered.top_pair_of_split hsplit hbefore
      have hpairCover := hlayout.2.2.2
      rw [hpair] at hpairCover
      have hprecedingSpec := hpairCover.member_spec (run := preceding) (by simp)
      have hprecedingTop := hpairCover.pair_spec
        (before := older) (after := []) (left := preceding) (right := top)
      have htopNew : top.endIndex = newRun.base := hcover.last_end_eq.trans hnewBase.symm
      have hnewEndFits :
          newRun.endIndex ≤ state.basekeys + state.listlen.toNat := by
        simp only [PendingRun.endIndex, hnewBase]
        omega
      have hgeometry := pendingBoundaryPower_geometry
        state.basekeys state.listlen preceding top newRun hlayout.1 hmax
        hprecedingSpec.1 hprecedingTop.2.2.2.2 htopNew
        hprecedingTop.2.1 hprecedingTop.2.2.2.1 hnewPositive
        hnewEndFits
      have hprecedingPowerEq := Option.some.inj (hprecedingPower.symm.trans hstoredExact)
      have hpqNe : precedingPower ≠ power := by
        simpa [hprecedingPowerEq, hpower] using hgeometry.1
      have hpq : precedingPower < power := by omega
      intro run hrun candidate hcandidate
      rw [hbefore] at hrun
      simp only [List.mem_append, List.mem_singleton] at hrun
      rcases hrun with hrun | rfl
      · have hbeforeIncreasing :
            IncreasingPendingPowers (older ++ [preceding]) := by
          simpa [hbefore] using hincreasingBefore
        exact (hbeforeIncreasing.power_lt_last hrun hcandidate
          hprecedingPower).trans hpq
      · rw [hcandidate] at hprecedingPower
        have : candidate = precedingPower := Option.some.inj hprecedingPower
        omega
  have hresultIncreasing :
      IncreasingPendingPowers state'.pending.toList := by
    rw [hresultPending]
    exact hincreasingBefore.append_of_upper hpowerRange hupper
  have hstateExact : ExactBoundaryPowers state.basekeys state.listlen
      (before ++ [top]) := by
    rw [← hsplit]
    exact hpowered.exact_boundary_powers
  have hresultExact : ExactBoundaryPowers state'.basekeys state'.listlen
      (state'.pending.toList ++ [newRun]) := by
    rw [hresultPending, hbasekeys, hlistlen]
    simpa [List.append_assoc] using
      hstateExact.set_last_and_append hpower
  have hresultNewBase : newRun.base = state'.basekeys + scanned := by
    simpa [hbasekeys] using hnewBase
  refine ⟨hresultLayout, hresultIncreasing, hresultExact,
    hresultNewBase, hnewNonnegative, hnewPositive, ?_, ?_⟩
  · simpa [hlistlen] using hnewWithin
  · exact newRun_not_mem_of_layout hresultLayout hresultNewBase

/-- Loop invariant for the transcribed collapse loop.  The `power` argument is
a fixed ghost boundary against `newRun`; after every strict top merge the
geometry theorem re-establishes that same equality for the merged top. -/
private theorem foundNewRunLoop_preserves_ready
    (fuel : Nat) (state : MergeState κ ν) (scanned : Nat)
    (before : List PendingRun) (top newRun : PendingRun) (power : Nat)
    (result : FoundNewRunResult κ ν)
    (hmax : state.listlen.toNat ≤ PY_LIST_MAX)
    (hlayout : PendingLayout state scanned)
    (hpowered : PoweredPrefix state)
    (hsplit : state.pending.toList = before ++ [top])
    (hnewBase : newRun.base = state.basekeys + scanned)
    (hnewNonnegative : newRun.len.Nonnegative)
    (hnewPositive : 0 < newRun.len.toNat)
    (hnewWithin : scanned + newRun.len.toNat ≤ state.listlen.toNat)
    (hpower : power =
      pendingBoundaryPower state.basekeys state.listlen top newRun)
    (hpowerRange : 1 ≤ power ∧ power ≤ 60)
    (hloop : foundNewRunLoop? fuel state power = some result)
    (hcode : result.returnCode = 0)
    (hfuel : result.fuelExhausted = false) :
    ReadyToPush result.state scanned newRun := by
  induction fuel generalizing state before top result with
  | zero =>
      simp only [foundNewRunLoop?] at hloop
      injection hloop with hresult
      subst result
      change true = false at hfuel
      contradiction
  | succ remaining ih =>
      have hsize := (pending_top_of_split hsplit).1
      have hready := setTopPower_establishes_ready state result.state scanned before top
        newRun power hmax hlayout hpowered hsplit hnewBase hnewNonnegative hnewPositive
        hnewWithin hpower hpowerRange
      have hwrite (hreturn : (match setTopPower? state power with
          | none => none
          | some s => some (⟨s, 0, false⟩ : FoundNewRunResult κ ν)) = some result) :
          setTopPower? state power = some result.state := by
        split at hreturn
        · contradiction
        next s hset =>
          rw [← Option.some.inj hreturn]
          exact hset
      rcases List.eq_nil_or_concat' before with hbefore | ⟨older, preceding, hbefore⟩
      · have hsingle : ¬ 1 < state.pending.size := by simp [hsize, hbefore]
        simp only [foundNewRunLoop?, hsingle, ite_false] at hloop
        exact hready (.inl hbefore) (hwrite hloop)
      · obtain ⟨hpair, hprecedingPower⟩ := hpowered.top_pair_of_split hsplit hbefore
        have hmany : 1 < state.pending.size := by simp [hsize, hbefore]
        have hlookup : state.pending[state.pending.size - 2]? = some preceding := by
          rw [← Array.getElem?_toList, hpair, hsize, hbefore]
          simp
        simp only [foundNewRunLoop?, hmany, ite_true, hlookup, hprecedingPower] at hloop
        split at hloop
        next hguard =>
          split at hloop
          · contradiction
          next merged hmerge =>
            split at hloop
            · obtain ⟨hmergedSplit, _, hmergedLayout, hmergedPowered, hmergedPower⟩ :=
                mergeTop_preserves_poweredPrefix state scanned older preceding top newRun
                  _ power merged hmax hlayout hpowered hpair hnewBase hnewPositive
                  hnewWithin hprecedingPower rfl hpower hguard hmerge
              obtain ⟨_, _, _, _, hlistlen, hbasekeys, _, _⟩ :=
                mergeAt_pending_frame_of_eq_some state (state.pending.size - 2) merged hmerge
              rw [← hlistlen] at hmax hnewWithin
              rw [← hbasekeys] at hnewBase
              exact ih merged.state older _ result hmax hmergedLayout hmergedPowered
                hmergedSplit hnewBase hnewWithin hmergedPower hloop hcode hfuel
            next hfailed =>
              injection hloop with hresult
              subst result
              change merged.fuelExhausted = false at hfuel
              exact (hfailed ⟨hcode, by simp [hfuel]⟩).elim
        next hguard =>
          exact hready (.inr ⟨older, preceding, _, hbefore, hprecedingPower, hguard⟩)
            (hwrite hloop)

/-- A successful, non-fuel-exhausted execution of the transcribed
`found_new_run` establishes exactly the policy facts needed by the caller's
unconditional push.  This theorem deliberately does not prove that such a
result exists; that fuel/safety obligation belongs to the assembly layer. -/
theorem foundNewRun_preserves_readyToPush
    (state : MergeState κ ν) (scanned : Nat) (newRun : PendingRun)
    (result : FoundNewRunResult κ ν)
    (hmax : state.listlen.toNat ≤ PY_LIST_MAX)
    (hlayout : PendingLayout state scanned)
    (hpowered : PoweredPrefix state)
    (hnewBase : newRun.base = state.basekeys + scanned)
    (hnewNonnegative : newRun.len.Nonnegative)
    (hnewPositive : 0 < newRun.len.toNat)
    (hnewWithin : scanned + newRun.len.toNat ≤ state.listlen.toNat)
    (hfound : foundNewRun? state newRun.len.toNat = some result)
    (hcode : result.returnCode = 0)
    (hfuel : result.fuelExhausted = false) :
    ReadyToPush result.state scanned newRun := by
  unfold foundNewRun? at hfound
  rcases List.eq_nil_or_concat' state.pending.toList with hpending | ⟨before, top, hsplit⟩
  · have hempty : state.pending.isEmpty = true := by
      rw [Array.isEmpty_iff_size_eq_zero]
      simpa using congrArg List.length hpending
    simp only [hempty, ite_true] at hfound
    injection hfound with hresult
    subst result
    change ReadyToPush state scanned newRun
    refine ⟨hlayout, ?_, ?_, hnewBase, hnewNonnegative, hnewPositive,
      hnewWithin, ?_⟩ <;> simp [hpending]
  · obtain ⟨_, hnonempty, htopLookup⟩ := pending_top_of_split hsplit
    have hcover := hlayout.2.2.2
    rw [hsplit] at hcover
    have htopSpec := hcover.member_spec (run := top) (by simp)
    have htopEnd := hcover.last_end_eq
    have hfits : top.base - state.basekeys + top.len.toNat +
        newRun.len.toNat ≤ state.listlen.toNat := by
      simp only [PendingRun.endIndex] at htopEnd
      omega
    have hvalid : ValidPowerloopInput (BitVec.ofNat 64 (top.base - state.basekeys))
        top.len newRun.len state.listlen := by
      simpa using validPowerloopInput_ofNat htopSpec.2.2.1 hnewPositive hfits hmax
    have hpowerRange := powerRange _ _ _ _ hvalid
    have hstopped := (powerloopTraceSafety _ _ _ _ hvalid).2
    simp only [hnonempty, Bool.false_eq_true, ite_false, htopLookup] at hfound
    split at hfound
    · simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hstopped, Bool.not_true,
        Bool.false_eq_true, ite_false] at hfound
      exact foundNewRunLoop_preserves_ready state.pending.size state scanned before top
        newRun _ result hmax hlayout hpowered hsplit hnewBase hnewNonnegative hnewPositive
        hnewWithin rfl ⟨hpowerRange.1, hpowerRange.2.1⟩ hfound hcode hfuel
    · contradiction

end CPythonListsort
