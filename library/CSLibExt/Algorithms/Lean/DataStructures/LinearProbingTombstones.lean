/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.OpenAddressing
public import Mathlib.Basic.Real.Basic

/-!
# Linear probing with tombstones and periodic rebuilding
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.LinearProbingTombstones

universe u

@[expose] public section

inductive Slot (K : Type u) where
  | free
  | key (value : K)
  | tombstone
  deriving DecidableEq

abbrev Table (K : Type u) (n : Nat) := Vector (Slot K) n

def liveKeys {K : Type u} {n : Nat} (table : Table K n) : List K :=
  table.toList.filterMap fun slot => match slot with
    | .key key => some key
    | _ => none

def empty (K : Type u) (n : Nat) : Table K n :=
  Vector.replicate n .free

/-- Unique keys, each reachable before a free slot in its circular probe sequence. -/
def Valid {K : Type u} {n : Nat} (hash : K → Nat) (hn : 0 < n)
    (table : Table K n) : Prop :=
  (liveKeys table).Nodup ∧
    ∀ (j : Fin n) (key : K), table.get j = .key key →
      ∃ i < n, OpenAddressing.linearProbe hash n hn key i = j ∧
        ∀ e < i, table.get (OpenAddressing.linearProbe hash n hn key e) ≠ .free

def probeSlots {K : Type u} {n : Nat} (hash : K → Nat) (hn : 0 < n)
    (key : K) : List (Fin n) :=
  (List.range n).map (OpenAddressing.linearProbe hash n hn key)

/-- Query `key`: scan its probe sequence in circular order from `hash key`, skipping
tombstones and slots holding other keys. Return the matching slot's index on a hit, and `none`
at the first free slot or after scanning all `n` slots. -/
def query {K : Type u} [DecidableEq K] {n : Nat} (hash : K → Nat) (hn : 0 < n)
    (table : Table K n) (key : K) : Option (Fin n) :=
  ((probeSlots hash hn key).find? fun j =>
    decide (table.get j = .free ∨ table.get j = .key key)).bind fun j =>
      if table.get j = .key key then some j else none

def erase {K : Type u} [DecidableEq K] {n : Nat} (hash : K → Nat) (hn : 0 < n)
    (table : Table K n) (key : K) : Table K n :=
  match query hash hn table key with
  | none => table
  | some j => table.set j.val .tombstone j.isLt

/-- Insert `key`: return `none` if `key` is already live. Otherwise write it into the first
free or tombstone slot of its probe sequence and return the updated table, or return `none` if
no such slot exists. The caller's input table is not modified. -/
def insert {K : Type u} [DecidableEq K] {n : Nat} (hash : K → Nat) (hn : 0 < n)
    (table : Table K n) (key : K) : Option (Table K n) :=
  if key ∈ liveKeys table then none else
    ((probeSlots hash hn key).find? fun j =>
      decide (table.get j = .free ∨ table.get j = .tombstone)).map fun j =>
        table.set j.val (.key key) j.isLt

/-- `after` is a rebuild of `before` when some duplicate-free order of exactly the live keys of
`before`, inserted one by one into the empty table, produces `after`, and `after` has the same
live keys as `before`, no tombstones, and is valid. -/
def Rebuilt {K : Type u} [DecidableEq K] {n : Nat} (hash : K → Nat) (hn : 0 < n)
    (before after : Table K n) : Prop :=
  ∃ order : List K, order.Nodup ∧
    (∀ key : K, key ∈ order ↔ key ∈ liveKeys before) ∧
    order.foldlM (insert hash hn) (empty K n) = some after ∧
    (∀ key : K, key ∈ liveKeys after ↔ key ∈ liveKeys before) ∧
    (∀ j : Fin n, after.get j ≠ .tombstone) ∧ Valid hash hn after

structure State (K : Type u) (n : Nat) where
  table : Table K n
  insertions : Nat

inductive Call (K : Type u) where
  | insert (key : K)
  | erase (key : K)
  deriving DecidableEq

/-- One transition with insertion period `R`, where the counter records successful insertions
since the last rebuild. A state whose counter is already at least `R` is rejected. A successful
insertion increments the counter and, on reaching `R`, rebuilds the table with `rebuild` and
resets the counter to `0`. Deleting a present key writes a tombstone and leaves the counter
unchanged. Rejected calls (inserting a live key, a full probe sequence, deleting an absent key)
have no next state. -/
def periodicStep {K : Type u} [DecidableEq K] {n : Nat} (hash : K → Nat)
    (hn : 0 < n) (R : Nat) (rebuild : Table K n → Table K n)
    (state : State K n) (call : Call K) : Option (State K n) :=
  if state.insertions < R then
    match call with
    | .insert key =>
        (insert hash hn state.table key).map fun table =>
          if state.insertions + 1 = R then ⟨rebuild table, 0⟩
          else ⟨table, state.insertions + 1⟩
    | .erase key =>
        if key ∈ liveKeys state.table then
          some ⟨erase hash hn state.table key, state.insertions⟩
        else none
  else none

/-- `step` implements the model with period `R` when one rebuilding routine `rebuild` both
satisfies `Rebuilt` on every valid table and yields `step = periodicStep hash hn R rebuild`. -/
def Implements {K : Type u} [DecidableEq K] {n : Nat} (hash : K → Nat) (hn : 0 < n)
    (R : Nat) (step : State K n → Call K → Option (State K n)) : Prop :=
  ∃ rebuild : Table K n → Table K n,
    (∀ table : Table K n, Valid hash hn table → Rebuilt hash hn table (rebuild table)) ∧
    step = periodicStep hash hn R rebuild

/-- A table is at load `x` when `x ≥ 1` and its number of live keys equals `(1 - 1/x) n`
exactly, without rounding. -/
def AtLoad {K : Type u} {n : Nat} (x : ℝ) (table : Table K n) : Prop :=
  1 ≤ x ∧ ((liveKeys table).length : ℝ) = (1 - 1 / x) * (n : ℝ)

/-- `ClassicalPeriod n R x` holds when `n > 0`, `x ≥ 1`, `R > 0` and `R = n / (2x)` exactly. It
recognizes that exact equality; it does not force an implementation to select this period. -/
def ClassicalPeriod (n R : Nat) (x : ℝ) : Prop :=
  0 < n ∧ 1 ≤ x ∧ 0 < R ∧ (R : ℝ) = (n : ℝ) / (2 * x)

/-- A trace `states`, `calls` hovers at load `x` when `step` implements the model with period
`R`, every state is valid with counter below `R`, every call succeeds into the next state, and
every even state is at load `x` exactly. The calls alternate insert, erase throughout, or erase,
insert throughout. -/
def Hovers {K : Type u} [DecidableEq K] {n : Nat} (hash : K → Nat) (hn : 0 < n)
    (R : Nat) (step : State K n → Call K → Option (State K n)) (x : ℝ)
    (states : Nat → State K n) (calls : Nat → Call K) : Prop :=
  Implements hash hn R step ∧
    (∀ t : Nat, Valid hash hn (states t).table ∧ (states t).insertions < R) ∧
    (∀ t : Nat, step (states t) (calls t) = some (states (t + 1))) ∧
    (∀ t : Nat, AtLoad x (states (2 * t)).table) ∧
    ((∀ t : Nat, ∃ a b : K,
        calls (2 * t) = .insert a ∧ calls (2 * t + 1) = .erase b) ∨
      (∀ t : Nat, ∃ a b : K,
        calls (2 * t) = .erase a ∧ calls (2 * t + 1) = .insert b))

structure Model (K : Type u) (n : Nat) where
  step : State K n → Call K → Option (State K n)
  classicalPeriod : ℝ → Prop
  hovers : ℝ → (Nat → State K n) → (Nat → Call K) → Prop

section Rebuild

variable {K : Type u} {n : Nat}

private theorem liveKeys_length_le (table : Table K n) : (liveKeys table).length ≤ n := by
  simpa only [liveKeys, Vector.length_toList] using List.length_filterMap_le _ table.toList

private theorem exists_free (table : Table K n) (clean : ∀ j, table.get j ≠ .tombstone)
    (room : (liveKeys table).length < n) : ∃ j, table.get j = .free := by
  classical
  by_contra absent
  have full : (liveKeys table).length = table.toList.length := by
    unfold liveKeys
    apply List.filterMap_length_eq_length.mpr
    intro slot mem
    obtain ⟨i, hi, hslot⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp mem)
    let j : Fin n := ⟨i, hi⟩
    have hget : table.get j = slot := hslot
    cases slot with
    | free => exact (absent ⟨j, hget⟩).elim
    | tombstone => exact (clean j hget).elim
    | key => rfl
  rw [Vector.length_toList] at full
  omega

private theorem liveKeys_set_free (table : Table K n) (j : Fin n) (key : K)
    (vacant : table.get j = .free) :
    (liveKeys (table.set j.val (.key key) j.isLt)).Perm (key :: liveKeys table) := by
  have hj : j.val < table.toList.length := by simp
  have hget : table.toList[j.val] = .free := by
    rw [Vector.getElem_toList]
    exact vacant
  have hsplit :
      table.toList.take j.val ++ .free :: table.toList.drop (j.val + 1) = table.toList := by
    rw [← hget, ← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hlength : (table.toList.take j.val).length = j.val := by simp
  have hset : table.toList.set j.val (.key key) =
      table.toList.take j.val ++ .key key :: table.toList.drop (j.val + 1) := by
    conv_lhs => rw [← hsplit]
    rw [List.set_append_right _ _ (by rw [hlength])]
    simp only [hlength, Nat.sub_self, List.set_cons_zero]
  unfold liveKeys
  rw [Vector.toList_set, hset]
  conv_rhs => rw [← hsplit]
  simp only [List.filterMap_append, List.filterMap_cons]
  exact List.perm_middle

private theorem exists_probe (hash : K → Nat) (hn : 0 < n) (key : K) (j : Fin n) :
    ∃ i < n, OpenAddressing.linearProbe hash n hn key i = j := by
  refine ⟨(j.val + n - hash key % n) % n, Nat.mod_lt _ hn, Fin.ext ?_⟩
  change (hash key + (j.val + n - hash key % n) % n) % n = j.val
  have hsum : hash key % n + (j.val + n - hash key % n) = j.val + n := by
    have := Nat.mod_lt (hash key) hn
    omega
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod (hash key) n, hsum]
  simp [Nat.mod_eq_of_lt j.isLt]

variable [DecidableEq K]

private theorem insert_fresh (hash : K → Nat) (hn : 0 < n) (table : Table K n) (key : K)
    (valid : Valid hash hn table) (clean : ∀ j, table.get j ≠ .tombstone)
    (fresh : key ∉ liveKeys table) (room : (liveKeys table).length < n) :
    ∃ after, insert hash hn table key = some after ∧
      (liveKeys after).Perm (key :: liveKeys table) ∧
      Valid hash hn after ∧ (∀ j, after.get j ≠ .tombstone) := by
  let probe := OpenAddressing.linearProbe hash n hn key
  let p (i : Nat) := decide (table.get (probe i) = .free ∨ table.get (probe i) = .tombstone)
  obtain ⟨j, hj⟩ := exists_free table clean room
  obtain ⟨e, he, hprobe⟩ := exists_probe hash hn key j
  have hpe : p e = true := by
    change probe e = j at hprobe
    simp [p, hprobe, hj]
  let i := (List.range n).findIdx p
  have hi : i < (List.range n).length :=
    List.findIdx_lt_length_of_exists ⟨e, List.mem_range.mpr he, hpe⟩
  have hin : i < n := by simpa using hi
  have hpi : p i = true := by
    simpa only [List.getElem_range] using (List.findIdx_getElem (p := p) (w := hi))
  have vacant : table.get (probe i) = .free :=
    (of_decide_eq_true hpi).resolve_right (clean _)
  have earlier (e : Nat) (he : e < i) : table.get (probe e) ≠ .free := by
    have hpe : p e = false := by
      simpa only [List.getElem_range] using (List.not_of_lt_findIdx (p := p) he)
    intro heq
    simp [p, heq] at hpe
  have hfind : (List.range n).find? p = some i := by
    rw [List.find?_eq_getElem?_findIdx, List.getElem?_eq_getElem hi, List.getElem_range]
  let after := table.set (probe i).val (.key key) (probe i).isLt
  have hins : insert hash hn table key = some after := by
    unfold insert
    rw [ite_eq_right fresh, probeSlots, List.find?_map]
    change (((List.range n).find? p).map probe).map _ = some after
    rw [hfind]
    rfl
  have hkeys := liveKeys_set_free table (probe i) key vacant
  have written : ∀ j : Fin n, after.get j = if probe i = j then .key key else table.get j := by
    intro j
    simp only [Fin.ext_iff]
    change after[j.val] = if (probe i).val = j.val then .key key else table[j.val]
    exact Vector.getElem_set (probe i).isLt j.isLt
  have occupied (j : Fin n) (h : table.get j ≠ .free) : after.get j ≠ .free := by
    rw [written]
    split <;> simp_all
  refine ⟨after, hins, hkeys, ⟨hkeys.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh, valid.1⟩), ?_⟩, ?_⟩
  · intro j k hk
    rw [written] at hk
    split at hk <;> rename_i h
    · obtain rfl : key = k := Slot.key.inj hk
      exact ⟨i, hin, h, fun e he => occupied _ (earlier e he)⟩
    · obtain ⟨e, he, hslot, hreach⟩ := valid.2 j k hk
      exact ⟨e, he, hslot, fun f hf => occupied _ (hreach f hf)⟩
  · intro j
    rw [written]
    split <;> simp_all

private theorem foldlM_insert (hash : K → Nat) (hn : 0 < n) (keys : List K)
    (table : Table K n) (valid : Valid hash hn table) (clean : ∀ j, table.get j ≠ .tombstone)
    (fresh : ∀ key ∈ keys, key ∉ liveKeys table) (nodup : keys.Nodup)
    (room : (liveKeys table).length + keys.length ≤ n) :
    ∃ after, keys.foldlM (insert hash hn) table = some after ∧
      (liveKeys after).Perm (keys ++ liveKeys table) ∧
      Valid hash hn after ∧ (∀ j, after.get j ≠ .tombstone) := by
  induction keys generalizing table with
  | nil => exact ⟨table, rfl, List.Perm.refl _, valid, clean⟩
  | cons key keys ih =>
    obtain ⟨keyAbsent, keysNodup⟩ := List.nodup_cons.mp nodup
    have room' : (liveKeys table).length < n := by
      simp only [List.length_cons] at room
      omega
    obtain ⟨next, hins, hperm, hvalid, hclean⟩ :=
      insert_fresh hash hn table key valid clean (fresh key (List.mem_cons_self ..)) room'
    have fresh' : ∀ k ∈ keys, k ∉ liveKeys next := by
      intro k hmem hnew
      rcases List.mem_cons.mp (hperm.mem_iff.mp hnew) with rfl | hold
      · exact keyAbsent hmem
      · exact fresh k (List.mem_cons_of_mem _ hmem) hold
    have sizeNext : (liveKeys next).length = (liveKeys table).length + 1 := hperm.length_eq
    have roomNext : (liveKeys next).length + keys.length ≤ n := by
      simp only [List.length_cons] at room
      omega
    obtain ⟨after, hfold, hkeys, hvalid', hclean'⟩ :=
      ih next hvalid hclean fresh' keysNodup roomNext
    refine ⟨after, ?_,
      hkeys.trans ((hperm.append_left keys).trans List.perm_middle), hvalid', hclean'⟩
    rw [List.foldlM_cons, hins]
    exact hfold

private def rebuild (hash : K → Nat) (hn : 0 < n) (table : Table K n) : Table K n :=
  ((liveKeys table).foldlM (insert hash hn) (empty K n)).getD table

private theorem rebuilt_rebuild (hash : K → Nat) (hn : 0 < n) (table : Table K n)
    (valid : Valid hash hn table) : Rebuilt hash hn table (rebuild hash hn table) := by
  have emptyKeys : liveKeys (empty K n) = [] := by simp [liveKeys, empty]
  have emptySlot (j : Fin n) : (empty K n).get j = .free := by
    change (Vector.replicate n (.free : Slot K))[j.val] = .free
    simp
  have emptyValid : Valid hash hn (empty K n) := by
    simp [Valid, emptyKeys, emptySlot]
  have capacity := liveKeys_length_le table
  obtain ⟨after, hfold, hperm, hvalid, hclean⟩ :=
    foldlM_insert hash hn (liveKeys table) (empty K n) emptyValid
      (by simp [emptySlot]) (by simp [emptyKeys]) valid.1 (by simpa [emptyKeys] using capacity)
  have hkeys : (liveKeys after).Perm (liveKeys table) := by
    simpa only [emptyKeys, List.append_nil] using hperm
  have hrebuild : rebuild hash hn table = after := by simp [rebuild, hfold]
  rw [hrebuild]
  exact ⟨liveKeys table, valid.1, fun _ => Iff.rfl, hfold, fun _ => hkeys.mem_iff, hclean, hvalid⟩

end Rebuild

end

/-- **Linear probing with tombstones and periodic rebuilding.** For a positive capacity `n`,
keys with decidable equality, a hash function, and a positive insertion period `R`, supply a
model whose transition function uses `query`, `insert`, and `erase`, with a rebuilding function
satisfying `Rebuilt` on every valid table. Queries stop at a matching key or a free slot and skip
other keys and tombstones. Deletion writes a tombstone; insertion writes the first free or
tombstone slot. `periodicStep` rebuilds immediately after each `R` successful insertions,
reinserting all live keys into a free table in an unspecified order.

The finite-table conventions are a scan of at most `n` slots, fresh-key insertions, deletion
of present keys, and an insertion counter initially zero after a rebuild. Failed operations
return no next state. Validity requires unique, probe-reachable keys; no finiteness assumption
on the key universe is needed. `ClassicalPeriod n R x` expresses `R = n / (2x)` exactly, with
no rounding convention. `Hovers hash hn R step x states calls` permits either alternating
phase, with exactly `(1 - 1/x)n` keys at the even states. These exact equalities restrict the
parameters to integral populations and periods. The model's period and hovering predicates are
required to coincide with these definitions; existence of a hovering workload is not asserted.
No expected-time bound is asserted.

Sources: Michael A. Bender, Bradley C. Kuszmaul, and William Kuszmaul,
*Linear Probing Revisited: Tombstones Mark the Demise of Primary Clustering*, FOCS 2021,
arXiv:2107.01250; Donald E. Knuth, *The Art of Computer Programming*, Volume 3:
*Sorting and Searching*, second edition, Addison-Wesley, 1998.
-/
public def linear_probing_with_tombstones {K : Type u} [DecidableEq K] (n : Nat)
    (hn : 0 < n) (hash : K → Nat) (R : Nat) (hR : 0 < R) :
    { model : Model K n //
      Implements hash hn R model.step ∧
        (∀ x : ℝ, model.classicalPeriod x ↔ ClassicalPeriod n R x) ∧
        (∀ (x : ℝ) (states : Nat → State K n) (calls : Nat → Call K),
          model.hovers x states calls ↔ Hovers hash hn R model.step x states calls) } := by
  let step := periodicStep hash hn R (rebuild hash hn)
  refine ⟨⟨step, fun x => 1 ≤ x ∧ (R : ℝ) = (n : ℝ) / (2 * x), Hovers hash hn R step⟩,
    ⟨rebuild hash hn, rebuilt_rebuild hash hn, rfl⟩, ?_, fun _ _ _ => Iff.rfl⟩
  intro x
  exact ⟨fun ⟨hx, hperiod⟩ => ⟨hn, hx, hR, hperiod⟩, fun h => ⟨h.2.1, h.2.2.2⟩⟩

end Cslib.Algorithms.Lean.LinearProbingTombstones
