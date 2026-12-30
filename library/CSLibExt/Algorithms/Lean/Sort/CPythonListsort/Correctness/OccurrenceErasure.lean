/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.OriginRelabelScan

@[expose] public section

/-!
# Erasure of occurrence tags

The functional-correctness development runs the implementation on keys tagged
with their original positions.  This module proves that those tags are ghost
data for execution: after structurally erasing every occurrence key, the full
tagged evaluator is exactly the ordinary untagged evaluator.  Optional payloads
and all control, allocation, pending-run, and fuel fields are preserved.
-/

namespace CPythonListsort

universe u v

variable {alpha : Type u} {nu : Type v}

/-- Forget the origin component of one occurrence-bearing synchronized entry. -/
def eraseOccurrenceEntry
    (entry : SortSliceEntry (Occurrence alpha) nu) : SortSliceEntry alpha nu :=
  { key := entry.key.value
    value := entry.value }

/-- Forget occurrence origins throughout a synchronized slice. -/
def eraseOccurrenceSlice
    (slice : SortSlice (Occurrence alpha) nu) : SortSlice alpha nu :=
  { entries := slice.entries.map eraseOccurrenceEntry }

/-- Project an occurrence comparator to values by supplying irrelevant origins. -/
def eraseOccurrenceComparator
    (compare : BoolComparator (Occurrence alpha)) : BoolComparator alpha :=
  fun left right =>
    compare { value := left, origin := 0 } { value := right, origin := 0 }

/-- Forget occurrence origins in initialized temporary cells. -/
def eraseOccurrenceTempStorage
    (storage : TempStorage (Occurrence alpha) nu) : TempStorage alpha nu :=
  { cells := storage.cells.map (Option.map eraseOccurrenceEntry)
    backing := storage.backing
    hasValues := storage.hasValues }

/-- Structurally erase occurrence origins from a merge state. -/
def eraseOccurrenceMergeState
    (state : MergeState (Occurrence alpha) nu) : MergeState alpha nu :=
  { min_gallop := state.min_gallop
    listlen := state.listlen
    basekeys := state.basekeys
    data := eraseOccurrenceSlice state.data
    a := eraseOccurrenceTempStorage state.a
    alloced := state.alloced
    pending := state.pending
    key_compare := eraseOccurrenceComparator state.key_compare
    mr_current := state.mr_current
    mr_e := state.mr_e
    mr_mask := state.mr_mask }

/-- Structurally erase occurrence origins from a top-level result. -/
def eraseOccurrenceListSortImplResult
    (result : ListSortImplResult (Occurrence alpha) nu) :
    ListSortImplResult alpha nu :=
  { state := eraseOccurrenceMergeState result.state
    returnCode := result.returnCode
    fuelExhausted := result.fuelExhausted }

@[simp]
theorem eraseOccurrenceComparator_occurrenceComparator
    (lt : BoolComparator alpha) :
    eraseOccurrenceComparator (occurrenceComparator lt) = lt := by
  rfl

@[simp]
theorem eraseOccurrenceEntry_key
    (entry : SortSliceEntry (Occurrence alpha) nu) :
    (eraseOccurrenceEntry entry).key = entry.key.value := rfl

@[simp]
theorem eraseOccurrenceEntry_value
    (entry : SortSliceEntry (Occurrence alpha) nu) :
    (eraseOccurrenceEntry entry).value = entry.value := rfl

@[simp]
theorem eraseOccurrenceSlice_entries
    (slice : SortSlice (Occurrence alpha) nu) :
    (eraseOccurrenceSlice slice).entries =
      slice.entries.map eraseOccurrenceEntry := rfl

@[simp]
theorem eraseOccurrenceSlice_entries_size
    (slice : SortSlice (Occurrence alpha) nu) :
    (eraseOccurrenceSlice slice).entries.size = slice.entries.size := by
  simp [eraseOccurrenceSlice]

@[simp]
theorem eraseOccurrenceTempStorage_cells
    (storage : TempStorage (Occurrence alpha) nu) :
    (eraseOccurrenceTempStorage storage).cells =
      storage.cells.map (Option.map eraseOccurrenceEntry) := rfl

@[simp]
theorem eraseOccurrenceTempStorage_cells_size
    (storage : TempStorage (Occurrence alpha) nu) :
    (eraseOccurrenceTempStorage storage).cells.size = storage.cells.size := by
  simp [eraseOccurrenceTempStorage]

@[simp]
theorem eraseOccurrenceMergeState_data
    (state : MergeState (Occurrence alpha) nu) :
    (eraseOccurrenceMergeState state).data = eraseOccurrenceSlice state.data := rfl

@[simp]
theorem eraseOccurrenceMergeState_tempStorage
    (state : MergeState (Occurrence alpha) nu) :
    (eraseOccurrenceMergeState state).a =
      eraseOccurrenceTempStorage state.a := rfl

@[simp]
theorem eraseOccurrenceMergeState_key_compare
    (state : MergeState (Occurrence alpha) nu) :
    (eraseOccurrenceMergeState state).key_compare =
      eraseOccurrenceComparator state.key_compare := rfl

@[simp]
theorem eraseOccurrenceMergeState_pending
    (state : MergeState (Occurrence alpha) nu) :
    (eraseOccurrenceMergeState state).pending = state.pending := rfl

@[simp]
theorem eraseOccurrenceMergeState_listlen
    (state : MergeState (Occurrence alpha) nu) :
    (eraseOccurrenceMergeState state).listlen = state.listlen := rfl

@[simp]
theorem eraseOccurrenceMergeState_basekeys
    (state : MergeState (Occurrence alpha) nu) :
    (eraseOccurrenceMergeState state).basekeys = state.basekeys := rfl

@[simp]
theorem eraseOccurrenceMergeState_alloced
    (state : MergeState (Occurrence alpha) nu) :
    (eraseOccurrenceMergeState state).alloced = state.alloced := rfl

@[simp]
theorem eraseOccurrenceMergeState_minrunState
    (state : MergeState (Occurrence alpha) nu) :
    (eraseOccurrenceMergeState state).minrunState = state.minrunState := rfl

@[simp]
theorem eraseOccurrenceMergeState_minGallop
    (state : MergeState (Occurrence alpha) nu) :
    (eraseOccurrenceMergeState state).min_gallop = state.min_gallop := rfl

@[simp]
theorem eraseOccurrenceMergeState_mrCurrent
    (state : MergeState (Occurrence alpha) nu) :
    (eraseOccurrenceMergeState state).mr_current = state.mr_current := rfl

@[simp]
theorem eraseOccurrenceMergeState_mrE
    (state : MergeState (Occurrence alpha) nu) :
    (eraseOccurrenceMergeState state).mr_e = state.mr_e := rfl

@[simp]
theorem eraseOccurrenceMergeState_mrMask
    (state : MergeState (Occurrence alpha) nu) :
    (eraseOccurrenceMergeState state).mr_mask = state.mr_mask := rfl

@[simp]
theorem eraseOccurrenceListSortImplResult_state
    (result : ListSortImplResult (Occurrence alpha) nu) :
    (eraseOccurrenceListSortImplResult result).state =
      eraseOccurrenceMergeState result.state := rfl

@[simp]
theorem eraseOccurrenceListSortImplResult_returnCode
    (result : ListSortImplResult (Occurrence alpha) nu) :
    (eraseOccurrenceListSortImplResult result).returnCode = result.returnCode := rfl

@[simp]
theorem eraseOccurrenceListSortImplResult_fuelExhausted
    (result : ListSortImplResult (Occurrence alpha) nu) :
    (eraseOccurrenceListSortImplResult result).fuelExhausted =
      result.fuelExhausted := rfl

@[simp]
theorem eraseOccurrenceSlice_tagSortSliceOccurrences
    (slice : SortSlice alpha nu) :
    eraseOccurrenceSlice (tagSortSliceOccurrences slice) = slice := by
  cases slice with
  | mk entries =>
      simp only [eraseOccurrenceSlice, tagSortSliceOccurrences]
      congr 1
      apply Array.ext <;>
        simp [eraseOccurrenceEntry]

@[simp]
theorem eraseOccurrenceInput_withOccurrenceKeys
    (input : ListSortInput alpha nu) :
    eraseOccurrenceSlice input.withOccurrenceKeys.slice = input.slice := by
  exact eraseOccurrenceSlice_tagSortSliceOccurrences input.slice

@[simp]
theorem eraseOccurrenceSlice_read
    (slice : SortSlice (Occurrence alpha) nu) (index : Int) :
    (eraseOccurrenceSlice slice).read? index =
      (slice.read? index).map eraseOccurrenceEntry := by
  by_cases hindex : 0 ≤ index <;>
    simp [eraseOccurrenceSlice, SortSlice.read?, hindex]

@[simp]
theorem eraseOccurrenceSlice_write
    (slice : SortSlice (Occurrence alpha) nu) (index : Int)
    (entry : SortSliceEntry (Occurrence alpha) nu) :
    (eraseOccurrenceSlice slice).write? index (eraseOccurrenceEntry entry) =
      (slice.write? index entry).map eraseOccurrenceSlice := by
  by_cases hindex : 0 ≤ index
  · by_cases hin : index.toNat < slice.entries.size
    · simp [eraseOccurrenceSlice, eraseOccurrenceEntry, SortSlice.write?,
        hindex, hin]
    · simp [eraseOccurrenceSlice, SortSlice.write?, hindex, hin]
  · simp [SortSlice.write?, hindex]

def eraseOccurrenceCursorResult
    (result : SortSlice.CursorResult (Occurrence alpha) nu) :
    SortSlice.CursorResult alpha nu :=
  { slice := eraseOccurrenceSlice result.slice
    dst := result.dst
    src := result.src }

def eraseOccurrenceReverseSliceResult
    (result : ReverseSliceResult (Occurrence alpha) nu) :
    ReverseSliceResult alpha nu :=
  { slice := eraseOccurrenceSlice result.slice
    fuelExhausted := result.fuelExhausted }

-- A search that returns only control data needs no erasure of its own.
private theorem eraseOccurrenceBindUnchanged {α β γ : Type*}
    {step : Option α} {erase : β → γ} {next : α → Option β} {plainNext : α → Option γ}
    (hnext : ∀ x, plainNext x = (next x).map erase) :
    step.bind plainNext = (step.bind next).map erase := by
  rw [Option.map_bind]
  exact Option.bind_congr fun x _ => hnext x

-- Erasure commutes with a sequence of fallible steps if it commutes with
-- the first step and with the continuation at every successful result.
private theorem eraseOccurrenceBind {α β γ δ : Type*}
    {tagged : Option α} {plain : Option β} {erase : α → β} {eraseResult : γ → δ}
    {next : α → Option γ} {plainNext : β → Option δ}
    (hstep : plain = tagged.map erase)
    (hnext : ∀ x, plainNext (erase x) = (next x).map eraseResult) :
    plain.bind plainNext = (tagged.bind next).map eraseResult := by
  rw [hstep, Option.bind_map]
  exact eraseOccurrenceBindUnchanged hnext

@[simp]
theorem eraseOccurrenceSlice_copyFrom
    (destination source : SortSlice (Occurrence alpha) nu) (dst src : Int) :
    (eraseOccurrenceSlice destination).copyFrom?
        (eraseOccurrenceSlice source) dst src =
      (destination.copyFrom? source dst src).map eraseOccurrenceSlice := by
  unfold SortSlice.copyFrom?
  exact eraseOccurrenceBind (eraseOccurrenceSlice_read source src)
    (eraseOccurrenceSlice_write destination dst)

@[simp]
theorem eraseOccurrenceSlice_copy
    (slice : SortSlice (Occurrence alpha) nu) (dst src : Int) :
    (eraseOccurrenceSlice slice).copy? dst src =
      (slice.copy? dst src).map eraseOccurrenceSlice := by
  simp [SortSlice.copy?, eraseOccurrenceSlice_copyFrom]

@[simp]
theorem eraseOccurrenceSlice_copyFromIncr
    (destination source : SortSlice (Occurrence alpha) nu) (dst src : Int) :
    (eraseOccurrenceSlice destination).copyFromIncr?
        (eraseOccurrenceSlice source) dst src =
      (destination.copyFromIncr? source dst src).map
        eraseOccurrenceCursorResult := by
  unfold SortSlice.copyFromIncr?
  exact eraseOccurrenceBind (eraseOccurrenceSlice_copyFrom destination source dst src)
    fun _ => rfl

@[simp]
theorem eraseOccurrenceSlice_copyFromDecr
    (destination source : SortSlice (Occurrence alpha) nu) (dst src : Int) :
    (eraseOccurrenceSlice destination).copyFromDecr?
        (eraseOccurrenceSlice source) dst src =
      (destination.copyFromDecr? source dst src).map
        eraseOccurrenceCursorResult := by
  unfold SortSlice.copyFromDecr?
  exact eraseOccurrenceBind (eraseOccurrenceSlice_copyFrom destination source dst src)
    fun _ => rfl

@[simp]
theorem eraseOccurrenceSlice_copyIncr
    (slice : SortSlice (Occurrence alpha) nu) (dst src : Int) :
    (eraseOccurrenceSlice slice).copyIncr? dst src =
      (slice.copyIncr? dst src).map eraseOccurrenceCursorResult := by
  simp [SortSlice.copyIncr?, eraseOccurrenceSlice_copyFromIncr]

@[simp]
theorem eraseOccurrenceSlice_copyDecr
    (slice : SortSlice (Occurrence alpha) nu) (dst src : Int) :
    (eraseOccurrenceSlice slice).copyDecr? dst src =
      (slice.copyDecr? dst src).map eraseOccurrenceCursorResult := by
  simp [SortSlice.copyDecr?, eraseOccurrenceSlice_copyFromDecr]

theorem eraseOccurrenceSlice_memcpyCore (count : Nat)
    (destination source : SortSlice (Occurrence alpha) nu) (dst src : Int) :
    SortSlice.memcpyCore? count (eraseOccurrenceSlice destination)
        (eraseOccurrenceSlice source) dst src =
      (SortSlice.memcpyCore? count destination source dst src).map
        eraseOccurrenceSlice := by
  induction count generalizing destination dst src with
  | zero => rfl
  | succ count ih =>
      simp only [SortSlice.memcpyCore?]
      exact eraseOccurrenceBind (eraseOccurrenceSlice_copyFrom destination source dst src)
        fun updated => ih updated (dst + 1) (src + 1)

theorem eraseOccurrenceSlice_memmoveForward (count : Nat)
    (slice : SortSlice (Occurrence alpha) nu) (dst src : Int) :
    SortSlice.memmoveForward? count (eraseOccurrenceSlice slice) dst src =
      (SortSlice.memmoveForward? count slice dst src).map
        eraseOccurrenceSlice := by
  induction count generalizing slice dst src with
  | zero => rfl
  | succ count ih =>
      simp only [SortSlice.memmoveForward?]
      exact eraseOccurrenceBind (eraseOccurrenceSlice_copy slice dst src)
        fun updated => ih updated (dst + 1) (src + 1)

theorem eraseOccurrenceSlice_memmoveBackward (count : Nat)
    (slice : SortSlice (Occurrence alpha) nu) (dst src : Int) :
    SortSlice.memmoveBackward? count (eraseOccurrenceSlice slice) dst src =
      (SortSlice.memmoveBackward? count slice dst src).map
        eraseOccurrenceSlice := by
  induction count generalizing slice dst src with
  | zero => rfl
  | succ count ih =>
      simp only [SortSlice.memmoveBackward?]
      exact eraseOccurrenceBind (eraseOccurrenceSlice_copy slice _ _)
        fun updated => ih updated dst src

@[simp]
theorem eraseOccurrenceSlice_memmove
    (slice : SortSlice (Occurrence alpha) nu) (dst src : Int) (count : Nat) :
    (eraseOccurrenceSlice slice).memmove? dst src count =
      (slice.memmove? dst src count).map eraseOccurrenceSlice := by
  simp only [SortSlice.memmove?]
  cases SortSlice.memmoveDirection dst src <;>
    simp [eraseOccurrenceSlice_memmoveForward,
      eraseOccurrenceSlice_memmoveBackward]

@[simp]
theorem eraseOccurrencePushPendingRun
    (state : MergeState (Occurrence alpha) nu) (run : PendingRun) :
    pushPendingRun (eraseOccurrenceMergeState state) run =
      eraseOccurrenceMergeState (pushPendingRun state run) := by
  rfl

@[simp]
theorem eraseOccurrenceInstallMinrunState
    (state : MergeState (Occurrence alpha) nu) (minrun : MinrunState) :
    installMinrunState (eraseOccurrenceMergeState state) minrun =
      eraseOccurrenceMergeState (installMinrunState state minrun) := by
  rfl

@[simp]
theorem eraseOccurrenceMergeState_setData
    (state : MergeState (Occurrence alpha) nu)
    (data : SortSlice (Occurrence alpha) nu) :
    { eraseOccurrenceMergeState state with
        data := eraseOccurrenceSlice data } =
      eraseOccurrenceMergeState { state with data := data } := by
  rfl

@[simp]
theorem eraseOccurrenceMergeState_setPending
    (state : MergeState (Occurrence alpha) nu) (pending : Array PendingRun) :
    { eraseOccurrenceMergeState state with pending := pending } =
      eraseOccurrenceMergeState { state with pending := pending } := by
  rfl

theorem expandedEraseOccurrenceMergeStateWithMinGallop
    (state : MergeState (Occurrence alpha) nu) (minGallop : PySSize) :
    ({ min_gallop := minGallop
       listlen := (eraseOccurrenceMergeState state).listlen
       basekeys := (eraseOccurrenceMergeState state).basekeys
       data := eraseOccurrenceSlice state.data
       a := eraseOccurrenceTempStorage state.a
       alloced := (eraseOccurrenceMergeState state).alloced
       pending := (eraseOccurrenceMergeState state).pending
       key_compare := (eraseOccurrenceMergeState state).key_compare
       mr_current := (eraseOccurrenceMergeState state).mr_current
       mr_e := (eraseOccurrenceMergeState state).mr_e
       mr_mask := (eraseOccurrenceMergeState state).mr_mask } :
        MergeState alpha nu) =
      eraseOccurrenceMergeState { state with min_gallop := minGallop } := by
  rfl

@[simp]
theorem iflt_eraseOccurrence
    (lt : BoolComparator alpha) (left right : Occurrence alpha) :
    iflt lt left.value right.value =
      iflt (occurrenceComparator lt) left right := by
  rfl

/-! ## Allocation and galloping -/

def eraseOccurrenceMergeGetmemResult
    (result : MergeGetmemResult (Occurrence alpha) nu) :
    MergeGetmemResult alpha nu :=
  { result with state := eraseOccurrenceMergeState result.state }

@[simp]
theorem eraseOccurrenceMergeGetmemResult_state
    (result : MergeGetmemResult (Occurrence alpha) nu) :
    (eraseOccurrenceMergeGetmemResult result).state =
      eraseOccurrenceMergeState result.state := rfl

@[simp]
theorem eraseOccurrenceMergeGetmemResult_outcome
    (result : MergeGetmemResult (Occurrence alpha) nu) :
    (eraseOccurrenceMergeGetmemResult result).outcome = result.outcome := rfl

@[simp]
theorem eraseOccurrenceMergeFreemem
    (state : MergeState (Occurrence alpha) nu) :
    mergeFreemem (eraseOccurrenceMergeState state) =
      eraseOccurrenceMergeState (mergeFreemem state) := by
  by_cases hinline : state.a.backing = .inline <;>
    simp [mergeFreemem, hinline, eraseOccurrenceMergeState,
      eraseOccurrenceTempStorage]

@[simp]
theorem eraseOccurrenceMergeGetmemAllocationLimit
    (storage : TempStorage (Occurrence alpha) nu) :
    mergeGetmemAllocationLimit (eraseOccurrenceTempStorage storage) =
      mergeGetmemAllocationLimit storage := by
  rfl

@[simp]
theorem eraseOccurrenceMergeGetmem
    (state : MergeState (Occurrence alpha) nu) (need : PySSize) :
    mergeGetmem (eraseOccurrenceMergeState state) need =
      eraseOccurrenceMergeGetmemResult (mergeGetmem state need) := by
  have hlimit :
      mergeGetmemAllocationLimit (eraseOccurrenceMergeState state).a =
        mergeGetmemAllocationLimit state.a := by rfl
  rw [mergeGetmem, mergeGetmem]
  rw [eraseOccurrenceMergeState_alloced, hlimit]
  by_cases hreuse : need.sle state.alloced = true
  · simp [hreuse, eraseOccurrenceMergeGetmemResult]
  · have hreuseFalse : need.sle state.alloced = false := by
      cases h : need.sle state.alloced <;> simp_all
    by_cases hguard : mergeGetmemAllocationLimit state.a < need.toNat
    · simp only [hreuseFalse, Bool.false_eq_true, if_false, hguard, if_true,
        eraseOccurrenceMergeGetmemResult]
      rw [eraseOccurrenceMergeFreemem]
    · simp only [hreuseFalse, Bool.false_eq_true, if_false, hguard]
      rw [eraseOccurrenceMergeFreemem]
      simp [eraseOccurrenceMergeGetmemResult, eraseOccurrenceMergeState,
        eraseOccurrenceTempStorage]

/-- Binding a continuation over a read of the erased slice is the same as binding
over the corresponding read of the tagged slice and erasing the entry read. -/
private theorem gallopBindOptionAcross_eraseOccurrenceSlice_read {beta : Type*}
    (slice : SortSlice (Occurrence alpha) nu) (index : Int)
    (next : SortSliceEntry alpha nu → Option beta) :
    gallopBindOptionAcross ((eraseOccurrenceSlice slice).read? index) next =
      gallopBindOptionAcross (slice.read? index)
        (fun entry => next (eraseOccurrenceEntry entry)) := by
  rw [eraseOccurrenceSlice_read]
  cases slice.read? index <;> rfl

theorem eraseOccurrenceGallopLeftRightExponential
    (lt : BoolComparator alpha) (fuel : Nat)
    (slice : SortSlice (Occurrence alpha) nu) (base : Int)
    (key : Occurrence alpha) (hint maxOffset lastOffset offset : Nat) :
    gallopLeftRightExponential? fuel lt (eraseOccurrenceSlice slice) base
        key.value hint maxOffset lastOffset offset =
      gallopLeftRightExponential? fuel (occurrenceComparator lt)
        slice base key hint maxOffset lastOffset offset := by
  induction fuel generalizing lastOffset offset with
  | zero => rfl
  | succ fuel ih =>
      simp only [gallopLeftRightExponential?,
        gallopBindOptionAcross_eraseOccurrenceSlice_read, eraseOccurrenceEntry_key,
        iflt_eraseOccurrence, ih]

theorem eraseOccurrenceGallopLeftLeftExponential
    (lt : BoolComparator alpha) (fuel : Nat)
    (slice : SortSlice (Occurrence alpha) nu) (base : Int)
    (key : Occurrence alpha) (hint maxOffset lastOffset offset : Nat) :
    gallopLeftLeftExponential? fuel lt (eraseOccurrenceSlice slice) base
        key.value hint maxOffset lastOffset offset =
      gallopLeftLeftExponential? fuel (occurrenceComparator lt)
        slice base key hint maxOffset lastOffset offset := by
  induction fuel generalizing lastOffset offset with
  | zero => rfl
  | succ fuel ih =>
      simp only [gallopLeftLeftExponential?,
        gallopBindOptionAcross_eraseOccurrenceSlice_read, eraseOccurrenceEntry_key,
        iflt_eraseOccurrence, ih]

theorem eraseOccurrenceGallopLeftBinary
    (lt : BoolComparator alpha) (fuel : Nat)
    (slice : SortSlice (Occurrence alpha) nu) (base : Int)
    (key : Occurrence alpha) (lower upper : Nat) :
    gallopLeftBinary? fuel lt (eraseOccurrenceSlice slice) base key.value
        lower upper =
      gallopLeftBinary? fuel (occurrenceComparator lt) slice base key
        lower upper := by
  induction fuel generalizing lower upper with
  | zero => rfl
  | succ fuel ih =>
      simp only [gallopLeftBinary?,
        gallopBindOptionAcross_eraseOccurrenceSlice_read, eraseOccurrenceEntry_key,
        iflt_eraseOccurrence, ih]

@[simp]
theorem eraseOccurrenceFinishGallopLeft
    (lt : BoolComparator alpha) (fuel : Nat)
    (slice : SortSlice (Occurrence alpha) nu) (base : Int)
    (key : Occurrence alpha) (n : Nat) (lastOffset upperOffset : Int)
    (exponentialFuelExhausted : Bool) :
    finishGallopLeft? fuel lt (eraseOccurrenceSlice slice) base key.value n
        lastOffset upperOffset exponentialFuelExhausted =
      finishGallopLeft? fuel (occurrenceComparator lt) slice base key n
        lastOffset upperOffset exponentialFuelExhausted := by
  unfold finishGallopLeft?
  simp [eraseOccurrenceGallopLeftBinary]

theorem eraseOccurrenceGallopRightLeftExponential
    (lt : BoolComparator alpha) (fuel : Nat)
    (slice : SortSlice (Occurrence alpha) nu) (base : Int)
    (key : Occurrence alpha) (hint maxOffset lastOffset offset : Nat) :
    gallopRightLeftExponential? fuel lt (eraseOccurrenceSlice slice) base
        key.value hint maxOffset lastOffset offset =
      gallopRightLeftExponential? fuel (occurrenceComparator lt)
        slice base key hint maxOffset lastOffset offset := by
  induction fuel generalizing lastOffset offset with
  | zero => rfl
  | succ fuel ih =>
      simp only [gallopRightLeftExponential?,
        gallopBindOptionAcross_eraseOccurrenceSlice_read, eraseOccurrenceEntry_key,
        iflt_eraseOccurrence, ih]

theorem eraseOccurrenceGallopRightRightExponential
    (lt : BoolComparator alpha) (fuel : Nat)
    (slice : SortSlice (Occurrence alpha) nu) (base : Int)
    (key : Occurrence alpha) (hint maxOffset lastOffset offset : Nat) :
    gallopRightRightExponential? fuel lt (eraseOccurrenceSlice slice) base
        key.value hint maxOffset lastOffset offset =
      gallopRightRightExponential? fuel (occurrenceComparator lt)
        slice base key hint maxOffset lastOffset offset := by
  induction fuel generalizing lastOffset offset with
  | zero => rfl
  | succ fuel ih =>
      simp only [gallopRightRightExponential?,
        gallopBindOptionAcross_eraseOccurrenceSlice_read, eraseOccurrenceEntry_key,
        iflt_eraseOccurrence, ih]

theorem eraseOccurrenceGallopRightBinary
    (lt : BoolComparator alpha) (fuel : Nat)
    (slice : SortSlice (Occurrence alpha) nu) (base : Int)
    (key : Occurrence alpha) (lower upper : Nat) :
    gallopRightBinary? fuel lt (eraseOccurrenceSlice slice) base key.value
        lower upper =
      gallopRightBinary? fuel (occurrenceComparator lt) slice base key
        lower upper := by
  induction fuel generalizing lower upper with
  | zero => rfl
  | succ fuel ih =>
      simp only [gallopRightBinary?,
        gallopBindOptionAcross_eraseOccurrenceSlice_read, eraseOccurrenceEntry_key,
        iflt_eraseOccurrence, ih]

@[simp]
theorem eraseOccurrenceFinishGallopRight
    (lt : BoolComparator alpha) (fuel : Nat)
    (slice : SortSlice (Occurrence alpha) nu) (base : Int)
    (key : Occurrence alpha) (n : Nat) (lastOffset upperOffset : Int)
    (exponentialFuelExhausted : Bool) :
    finishGallopRight? fuel lt (eraseOccurrenceSlice slice) base key.value n
        lastOffset upperOffset exponentialFuelExhausted =
      finishGallopRight? fuel (occurrenceComparator lt) slice base key n
        lastOffset upperOffset exponentialFuelExhausted := by
  unfold finishGallopRight?
  simp [eraseOccurrenceGallopRightBinary]

@[simp]
theorem eraseOccurrenceGallopLeft
    (lt : BoolComparator alpha)
    (state : MergeState (Occurrence alpha) nu)
    (slice : SortSlice (Occurrence alpha) nu) (base : Int)
    (key : Occurrence alpha) (n hint : Nat)
    (hcompare : state.key_compare = occurrenceComparator lt) :
    gallopLeft? (eraseOccurrenceMergeState state)
        (eraseOccurrenceSlice slice) base key.value n hint =
      gallopLeft? state slice base key n hint := by
  unfold gallopLeft?
  simp only [eraseOccurrenceMergeState_key_compare, hcompare,
    eraseOccurrenceComparator_occurrenceComparator,
    gallopBindOptionAcross_eraseOccurrenceSlice_read, eraseOccurrenceEntry_key,
    iflt_eraseOccurrence, eraseOccurrenceGallopLeftRightExponential,
    eraseOccurrenceGallopLeftLeftExponential, eraseOccurrenceFinishGallopLeft]

@[simp]
theorem eraseOccurrenceGallopRight
    (lt : BoolComparator alpha)
    (state : MergeState (Occurrence alpha) nu)
    (slice : SortSlice (Occurrence alpha) nu) (base : Int)
    (key : Occurrence alpha) (n hint : Nat)
    (hcompare : state.key_compare = occurrenceComparator lt) :
    gallopRight? (eraseOccurrenceMergeState state)
        (eraseOccurrenceSlice slice) base key.value n hint =
      gallopRight? state slice base key n hint := by
  unfold gallopRight?
  simp only [eraseOccurrenceMergeState_key_compare, hcompare,
    eraseOccurrenceComparator_occurrenceComparator,
    gallopBindOptionAcross_eraseOccurrenceSlice_read, eraseOccurrenceEntry_key,
    iflt_eraseOccurrence, eraseOccurrenceGallopRightLeftExponential,
    eraseOccurrenceGallopRightRightExponential, eraseOccurrenceFinishGallopRight]

/-! ## Front-end evaluator erasure -/

variable {alpha : Type u} {nu : Type v}

-- For a common guard, prove erasure on each branch without splitting the
-- continuations nested inside it.
private theorem eraseOccurrenceIf {α β : Type*} {erase : α → β}
    {p : Prop} [dec : Decidable p] {t e : Option α} {plainThen plainElse : Option β}
    (ht : plainThen = t.map erase) (he : plainElse = e.map erase) :
    (if p then plainThen else plainElse) = (if p then t else e).map erase := by
  rw [ht, he, apply_ite (Option.map erase)]

/-! ## Slice reversal -/

theorem eraseOccurrenceReverseSliceLoop (fuel : Nat)
    (slice : SortSlice (Occurrence alpha) nu) (lo hi : Int) :
    reverseSliceLoop? fuel (eraseOccurrenceSlice slice) lo hi =
      (reverseSliceLoop? fuel slice lo hi).map
        eraseOccurrenceReverseSliceResult := by
  induction fuel generalizing slice lo hi with
  | zero => rfl
  | succ fuel ih =>
      simp only [reverseSliceLoop?]
      refine eraseOccurrenceIf ?_ rfl
      refine eraseOccurrenceBind (eraseOccurrenceSlice_read slice lo) fun left => ?_
      refine eraseOccurrenceBind (eraseOccurrenceSlice_read slice hi) fun right => ?_
      refine eraseOccurrenceBind (eraseOccurrenceSlice_write slice lo right) fun afterLeft => ?_
      exact eraseOccurrenceBind (eraseOccurrenceSlice_write afterLeft hi left)
        fun afterRight => ih afterRight (lo + 1) (hi - 1)

@[simp]
theorem eraseOccurrenceReverseSlice
    (slice : SortSlice (Occurrence alpha) nu) (lo hi : Int) :
    reverseSlice? (eraseOccurrenceSlice slice) lo hi =
      (reverseSlice? slice lo hi).map eraseOccurrenceReverseSliceResult := by
  unfold reverseSlice?
  refine eraseOccurrenceIf ?_ rfl
  exact eraseOccurrenceIf (eraseOccurrenceReverseSliceLoop (hi - lo).toNat slice lo (hi - 1)) rfl

@[simp]
theorem eraseOccurrenceSortsliceReverse
    (slice : SortSlice (Occurrence alpha) nu) (base : Int) (count : Nat) :
    sortsliceReverse? (eraseOccurrenceSlice slice) base count =
      (sortsliceReverse? slice base count).map
        eraseOccurrenceReverseSliceResult := by
  simp [sortsliceReverse?, eraseOccurrenceReverseSlice]

/-! ## Natural-run detection -/

def eraseOccurrenceCountRunResult
    (result : CountRunResult (Occurrence alpha) nu) :
    CountRunResult alpha nu :=
  { result with slice := eraseOccurrenceSlice result.slice }

@[simp]
theorem eraseOccurrenceCountRunResult_slice
    (result : CountRunResult (Occurrence alpha) nu) :
    (eraseOccurrenceCountRunResult result).slice =
      eraseOccurrenceSlice result.slice := rfl

@[simp]
theorem eraseOccurrenceCountRunResult_length
    (result : CountRunResult (Occurrence alpha) nu) :
    (eraseOccurrenceCountRunResult result).length = result.length := rfl

@[simp]
theorem eraseOccurrenceCountRunResult_fuel
    (result : CountRunResult (Occurrence alpha) nu) :
    (eraseOccurrenceCountRunResult result).fuelExhausted =
      result.fuelExhausted := rfl

def eraseOccurrenceReverseEqualResult
    (result : ReverseEqualResult (Occurrence alpha) nu) :
    ReverseEqualResult alpha nu :=
  { result with slice := eraseOccurrenceSlice result.slice }

@[simp]
theorem eraseOccurrenceReverseEqualResult_slice
    (result : ReverseEqualResult (Occurrence alpha) nu) :
    (eraseOccurrenceReverseEqualResult result).slice =
      eraseOccurrenceSlice result.slice := rfl

@[simp]
theorem eraseOccurrenceReverseEqualResult_fuel
    (result : ReverseEqualResult (Occurrence alpha) nu) :
    (eraseOccurrenceReverseEqualResult result).fuelExhausted =
      result.fuelExhausted := rfl

def eraseOccurrenceDescendingScanResult
    (result : DescendingScanResult (Occurrence alpha) nu) :
    DescendingScanResult alpha nu :=
  { result with slice := eraseOccurrenceSlice result.slice }

@[simp]
theorem eraseOccurrenceDescendingScanResult_slice
    (result : DescendingScanResult (Occurrence alpha) nu) :
    (eraseOccurrenceDescendingScanResult result).slice =
      eraseOccurrenceSlice result.slice := rfl

@[simp]
theorem eraseOccurrenceDescendingScanResult_length
    (result : DescendingScanResult (Occurrence alpha) nu) :
    (eraseOccurrenceDescendingScanResult result).length = result.length := rfl

@[simp]
theorem eraseOccurrenceDescendingScanResult_equalTail
    (result : DescendingScanResult (Occurrence alpha) nu) :
    (eraseOccurrenceDescendingScanResult result).equalTail =
      result.equalTail := rfl

@[simp]
theorem eraseOccurrenceDescendingScanResult_fuel
    (result : DescendingScanResult (Occurrence alpha) nu) :
    (eraseOccurrenceDescendingScanResult result).fuelExhausted =
      result.fuelExhausted := rfl

@[simp]
theorem iflt_eraseOccurrenceEntry_occurrenceComparator
    (lt : BoolComparator alpha)
    (left right : SortSliceEntry (Occurrence alpha) nu) :
    iflt lt (eraseOccurrenceEntry left).key
        (eraseOccurrenceEntry right).key =
      iflt (occurrenceComparator lt) left.key right.key := by
  rfl

private theorem countRunBindOptionAcross_eq_bind {α β : Type*} (x : Option α) (f : α → Option β) :
    countRunBindOptionAcross x f = x.bind f := by
  cases x <;> rfl

theorem eraseOccurrenceAscendingScan (lt : BoolComparator alpha)
    (fuel : Nat) (slice : SortSlice (Occurrence alpha) nu) (base : Int)
    (nremaining n : Nat) :
    ascendingScan? fuel lt (eraseOccurrenceSlice slice)
        base nremaining n =
      ascendingScan? fuel (occurrenceComparator lt) slice
        base nremaining n := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
      simp only [ascendingScan?, countRunBindOptionAcross_eq_bind,
        eraseOccurrenceSlice_read, Option.bind_map, Function.comp_def,
        iflt_eraseOccurrenceEntry_occurrenceComparator, ih]

@[simp]
theorem eraseOccurrenceReverseLastEqual
    (slice : SortSlice (Occurrence alpha) nu) (base : Int) (n neq : Nat) :
    reverseLastEqual? (eraseOccurrenceSlice slice) base n neq =
      (reverseLastEqual? slice base n neq).map
        eraseOccurrenceReverseEqualResult := by
  unfold reverseLastEqual?
  refine eraseOccurrenceIf rfl ?_
  exact eraseOccurrenceBind (eraseOccurrenceSortsliceReverse slice _ _) fun _ => rfl

theorem eraseOccurrenceDescendingScan (lt : BoolComparator alpha)
    (fuel : Nat) (slice : SortSlice (Occurrence alpha) nu) (base : Int)
    (nremaining n neq : Nat) :
    descendingScan? fuel lt (eraseOccurrenceSlice slice)
        base nremaining n neq =
      (descendingScan? fuel (occurrenceComparator lt) slice
        base nremaining n neq).map eraseOccurrenceDescendingScanResult := by
  induction fuel generalizing slice n neq with
  | zero => rfl
  | succ fuel ih =>
      simp only [descendingScan?]
      refine eraseOccurrenceIf ?_ rfl
      refine eraseOccurrenceBind (eraseOccurrenceSlice_read slice _) fun previous => ?_
      refine eraseOccurrenceBind (eraseOccurrenceSlice_read slice _) fun next => ?_
      simp only [iflt_eraseOccurrenceEntry_occurrenceComparator]
      refine eraseOccurrenceIf ?_ ?_
      · refine eraseOccurrenceBind (eraseOccurrenceReverseLastEqual slice base n neq)
          fun reversed => ?_
        exact eraseOccurrenceIf rfl (ih reversed.slice (n + 1) 0)
      · exact eraseOccurrenceIf rfl (ih slice (n + 1) (neq + 1))

theorem eraseOccurrenceFinishDescending (lt : BoolComparator alpha)
    (state : MergeState (Occurrence alpha) nu)
    (slice : SortSlice (Occurrence alpha) nu) (base : Int)
    (nremaining n : Nat)
    (hcompare : state.key_compare = occurrenceComparator lt) :
    finishDescending? (eraseOccurrenceMergeState state)
        (eraseOccurrenceSlice slice) base nremaining n =
      (finishDescending? state slice base nremaining n).map
        eraseOccurrenceCountRunResult := by
  unfold finishDescending?
  simp only [eraseOccurrenceMergeState_key_compare, hcompare,
    eraseOccurrenceComparator_occurrenceComparator]
  refine eraseOccurrenceBind (eraseOccurrenceDescendingScan lt nremaining slice base nremaining n 0)
    fun descending => ?_
  refine eraseOccurrenceIf (p := descending.fuelExhausted) rfl ?_
  refine eraseOccurrenceBind (eraseOccurrenceReverseLastEqual descending.slice base
    descending.length descending.equalTail) fun equalReversed => ?_
  refine eraseOccurrenceIf (p := equalReversed.fuelExhausted) rfl ?_
  refine eraseOccurrenceBind (eraseOccurrenceSortsliceReverse equalReversed.slice base
    descending.length) fun wholeReversed => ?_
  refine eraseOccurrenceIf (p := wholeReversed.fuelExhausted) rfl ?_
  simp only [eraseOccurrenceReverseSliceResult, eraseOccurrenceDescendingScanResult_length,
    eraseOccurrenceAscendingScan, countRunBindOptionAcross_eq_bind]
  exact eraseOccurrenceBindUnchanged fun _ => rfl

theorem eraseOccurrenceCountRun (lt : BoolComparator alpha)
    (state : MergeState (Occurrence alpha) nu)
    (slice : SortSlice (Occurrence alpha) nu) (base : Int)
    (nremaining : Nat)
    (hcompare : state.key_compare = occurrenceComparator lt) :
    countRun? (eraseOccurrenceMergeState state)
        (eraseOccurrenceSlice slice) base nremaining =
      (countRun? state slice base nremaining).map
        eraseOccurrenceCountRunResult := by
  unfold countRun?
  simp only [eraseOccurrenceMergeState_key_compare, hcompare,
    eraseOccurrenceComparator_occurrenceComparator, eraseOccurrenceAscendingScan,
    countRunBindOptionAcross_eq_bind]
  refine eraseOccurrenceIf ?_ rfl
  refine eraseOccurrenceBindUnchanged fun ascending => ?_
  refine eraseOccurrenceIf (p := ascending.fuelExhausted) rfl ?_
  refine eraseOccurrenceIf (p := ascending.length = nremaining) rfl ?_
  have finish := fun s => eraseOccurrenceFinishDescending lt state s base nremaining
    (ascending.length + 1) hcompare
  refine eraseOccurrenceIf ?_ (finish slice)
  refine eraseOccurrenceBind (eraseOccurrenceSlice_read slice base) fun first => ?_
  refine eraseOccurrenceBind (eraseOccurrenceSlice_read slice _) fun last => ?_
  rw [iflt_eraseOccurrenceEntry_occurrenceComparator]
  refine eraseOccurrenceIf rfl ?_
  refine eraseOccurrenceBind (eraseOccurrenceSortsliceReverse slice base ascending.length)
    fun reversed => ?_
  exact eraseOccurrenceIf rfl (finish reversed.slice)

/-! ## Stable binary insertion -/

def eraseOccurrenceBinarysortResult
    (result : BinarysortResult (Occurrence alpha) nu) :
    BinarysortResult alpha nu :=
  { result with slice := eraseOccurrenceSlice result.slice }

@[simp]
theorem eraseOccurrenceBinarysortResult_slice
    (result : BinarysortResult (Occurrence alpha) nu) :
    (eraseOccurrenceBinarysortResult result).slice =
      eraseOccurrenceSlice result.slice := rfl

@[simp]
theorem eraseOccurrenceBinarysortResult_fuel
    (result : BinarysortResult (Occurrence alpha) nu) :
    (eraseOccurrenceBinarysortResult result).fuelExhausted =
      result.fuelExhausted := rfl

private theorem binarysortBindOptionAcross_eq_bind {α β : Type*} (x : Option α) (f : α → Option β) :
    binarysortBindOptionAcross x f = x.bind f := by
  cases x <;> rfl

theorem eraseOccurrenceBinarysortSearch (lt : BoolComparator alpha)
    (fuel : Nat) (slice : SortSlice (Occurrence alpha) nu) (base : Int)
    (pivot : SortSliceEntry (Occurrence alpha) nu) (left right : Nat) :
    binarysortSearch? fuel lt (eraseOccurrenceSlice slice) base
        (eraseOccurrenceEntry pivot) left right =
      binarysortSearch? fuel (occurrenceComparator lt) slice base pivot
        left right := by
  induction fuel generalizing left right with
  | zero => rfl
  | succ fuel ih =>
      simp only [binarysortSearch?, binarysortBindOptionAcross_eq_bind,
        eraseOccurrenceSlice_read, Option.bind_map, Function.comp_def,
        iflt_eraseOccurrenceEntry_occurrenceComparator, ih]

theorem eraseOccurrenceBinarysortLoop (lt : BoolComparator alpha)
    (fuel : Nat) (state : MergeState (Occurrence alpha) nu)
    (slice : SortSlice (Occurrence alpha) nu) (base : Int) (n ok : Nat)
    (hcompare : state.key_compare = occurrenceComparator lt) :
    binarysortLoop? fuel (eraseOccurrenceMergeState state)
        (eraseOccurrenceSlice slice) base n ok =
      (binarysortLoop? fuel state slice base n ok).map
        eraseOccurrenceBinarysortResult := by
  induction fuel generalizing slice ok with
  | zero => rfl
  | succ fuel ih =>
      simp only [binarysortLoop?, binarysortBindOptionAcross_eq_bind,
        eraseOccurrenceMergeState_key_compare, hcompare,
        eraseOccurrenceComparator_occurrenceComparator]
      refine eraseOccurrenceIf ?_ rfl
      refine eraseOccurrenceBind (eraseOccurrenceSlice_read slice _) fun pivot => ?_
      rw [eraseOccurrenceBinarysortSearch]
      refine eraseOccurrenceBindUnchanged fun search => ?_
      refine eraseOccurrenceIf rfl ?_
      refine eraseOccurrenceBind (eraseOccurrenceSlice_memmove slice _ _ _) fun moved => ?_
      exact eraseOccurrenceBind (eraseOccurrenceSlice_write moved _ pivot)
        fun inserted => ih inserted (ok + 1)

@[simp]
theorem eraseOccurrenceBinarysort (lt : BoolComparator alpha)
    (state : MergeState (Occurrence alpha) nu)
    (slice : SortSlice (Occurrence alpha) nu) (base : Int) (n ok : Nat)
    (hcompare : state.key_compare = occurrenceComparator lt) :
    binarysort? (eraseOccurrenceMergeState state)
        (eraseOccurrenceSlice slice) base n ok =
      (binarysort? state slice base n ok).map
        eraseOccurrenceBinarysortResult := by
  unfold binarysort?
  refine eraseOccurrenceIf ?_ rfl
  exact eraseOccurrenceBinarysortLoop lt n state slice base n _ hcompare


end CPythonListsort
