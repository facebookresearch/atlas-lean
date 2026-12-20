/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Hoare.AsyncDisk

/-!
# Write-ahead data journaling on the asynchronous disk model

Journal records, transactions and their normal program, and the journal scan that recovery uses.
`DataJournalingModel` specifies a data-journaling protocol on the asynchronous disk model by an
equation or an equivalence for each operation, and `writeAheadDataJournaling` defines each
operation as the right-hand side of its specification.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Hoare.AsyncDisk.Journaling

/-- The kind of a block: `data` or `metadata`. -/
inductive BlockKind where
  | data
  | metadata

/-- A whole-block update, including its home address. -/
structure Update (Value : Type*) where
  home : ℕ
  kind : BlockKind
  value : Value

/-- The contents of one block in the journaling model: `empty`; home contents
$\mathrm{contents}\ k\ v$, a block of kind `k` with value `v`; a transaction-begin record
$\mathrm{begin}\ i$; a payload record $\mathrm{payload}\ i\ u$, carrying update `u` of transaction
`i`; or a commit record $\mathrm{commit}\ i$. Journal slots and home addresses both hold such
values. -/
inductive Record (Value : Type*) where
  | empty
  | contents (kind : BlockKind) (value : Value)
  | begin (id : ℕ)
  | payload (id : ℕ) (update : Update Value)
  | commit (id : ℕ)

/-- A transaction: an identifier `id`, a list of whole-block `updates`, and a list of journal
`slots` (addresses). The structure does not constrain the slots; `Available` requires them to be
consecutive in the supplied journal order, one per begin, payload and commit record. -/
structure Transaction (Value : Type*) where
  id : ℕ
  updates : List (Update Value)
  slots : List ℕ

/-- A disk action: $\mathrm{write}\ a\ r$ (write record `r` at address `a`) or `sync` (a global disk
sync). -/
inductive Action (Value : Type*) where
  | write (address : ℕ) (record : Record Value)
  | sync

noncomputable def execute (size : ℕ) (Value : Type*) (actions : List (Action Value))
    (disk : Disk size (Record Value)) : Option (Disk size (Record Value)) :=
  actions.foldl (fun result action => result.bind fun current =>
    match action with
    | .write address record => (AsyncDisk.model size (Record Value)).write current address record
    | .sync => some ((AsyncDisk.model size (Record Value)).sync current)) (some disk)

def homeWrites (Value : Type*) (updates : List (Update Value)) : List (Action Value) :=
  updates.map fun update => .write update.home (.contents update.kind update.value)

/-- The normal program of a transaction, as a list of actions: write the begin record and then each
payload record to the transaction's slots, pairing them in order (the pairing stops at the shorter
list), sync, write the commit record to the last slot (address $0$ when there are no slots), sync,
write each update's contents to its home address, sync, write `empty` to every slot, and sync. -/
def transactionActions (Value : Type*) (transaction : Transaction Value) : List (Action Value) :=
  ((transaction.slots.zip
      (.begin transaction.id :: transaction.updates.map (.payload transaction.id))).map
      fun (address, record) => .write address record) ++
    [.sync, .write (transaction.slots.getLast?.getD 0) (.commit transaction.id), .sync] ++
    homeWrites Value transaction.updates ++ [.sync] ++
    (transaction.slots.map fun address => .write address .empty) ++ [.sync]

/-- A transaction is available on a disk for a journal (a list of addresses) when: the journal has
no repeated address; the transaction's slots occur consecutively in the journal; there are exactly
two more slots than updates (one per begin, payload and commit record); the updates' home addresses
are distinct and none lies in the journal; and every slot reads `empty` in every possible crash
outcome of the disk. The predicate does not require home addresses to be present. -/
noncomputable def Available (size : ℕ) (Value : Type*) (journal : List ℕ)
    (transaction : Transaction Value) (disk : Disk size (Record Value)) : Prop :=
  journal.Nodup ∧ transaction.slots.IsInfix journal ∧
    transaction.slots.length = transaction.updates.length + 2 ∧
    (transaction.updates.map Update.home).Nodup ∧
    (∀ update ∈ transaction.updates, update.home ∉ journal) ∧
    ∀ address ∈ transaction.slots, ∀ crashed : Disk size (Record Value),
      (AsyncDisk.model size (Record Value)).crash disk crashed →
        (AsyncDisk.model size (Record Value)).read crashed address = some .empty

/-- The pending fragment is separate from the completed transactions, in scan order. -/
structure ScanState (Value : Type*) where
  pending : Option (ℕ × List (Update Value))
  committed : List (ℕ × List (Update Value))

def scanStep (Value : Type*) (state : ScanState Value) (record : Record Value) :
    ScanState Value :=
  match record with
  | .begin id => ⟨some (id, []), state.committed⟩
  | .payload id update =>
      match state.pending with
      | some (pendingId, updates) =>
          if id = pendingId then ⟨some (id, updates ++ [update]), state.committed⟩
          else ⟨none, state.committed⟩
      | none => ⟨none, state.committed⟩
  | .commit id =>
      match state.pending with
      | some (pendingId, updates) =>
          if id = pendingId then ⟨none, state.committed ++ [(id, updates)]⟩
          else ⟨none, state.committed⟩
      | none => ⟨none, state.committed⟩
  | .empty | .contents _ _ => ⟨none, state.committed⟩

/-- Scan journal records in order and return the completed transactions, in scan order, each with
its updates in payload order. A begin record for id `i` starts a new fragment, discarding any
unfinished one; a payload record for the current fragment's id appends its update; a commit record
for that id completes the fragment. Any other record (a payload or commit with another id or with no
fragment open, an `empty` block or home contents) discards the unfinished fragment. -/
def scan (Value : Type*) (records : List (Record Value)) : List (ℕ × List (Update Value)) :=
  (records.foldl (scanStep Value) ⟨none, []⟩).committed

noncomputable def readJournal (size : ℕ) (Value : Type*) (journal : List ℕ)
    (disk : Disk size (Record Value)) : Option (List (Record Value)) :=
  journal.foldl (fun result address => result.bind fun records =>
    ((AsyncDisk.model size (Record Value)).read disk address).map
      fun record => records ++ [record]) (some [])

/-- A data-journaling protocol on the asynchronous disk model, for a given journal (a list of
addresses): `run` executes the transaction's normal program (`transactionActions`) when the
transaction is `Available`, and fails otherwise; `recover` reads every journal address in order
(failing if a read fails), scans the records, and, when the journal has no repeated address and no
replayed home address lies in the journal, executes the home writes of every completed transaction
in scan order and syncs the result, failing otherwise; `crashThenRecover` relates a disk to every
result of one crash followed by a successful `recover`. -/
structure DataJournalingModel (size : ℕ) (Value : Type*) where
  run : List ℕ → Transaction Value → Disk size (Record Value) → Option (Disk size (Record Value))
  recover : List ℕ → Disk size (Record Value) → Option (Disk size (Record Value))
  crashThenRecover : List ℕ → Disk size (Record Value) → Disk size (Record Value) → Prop
  run_spec : ∀ (journal : List ℕ) (transaction : Transaction Value)
    (disk : Disk size (Record Value)),
    letI := Classical.propDecidable
    run journal transaction disk =
      if Available size Value journal transaction disk then
        execute size Value (transactionActions Value transaction) disk else none
  recover_spec : ∀ (journal : List ℕ) (crashed : Disk size (Record Value)),
    letI := Classical.propDecidable
    recover journal crashed = (readJournal size Value journal crashed).bind fun records =>
      let transactions := scan Value records
      if journal.Nodup ∧ ∀ transaction ∈ transactions,
          ∀ update ∈ transaction.2, update.home ∉ journal then
        execute size Value (transactions.flatMap fun transaction =>
          homeWrites Value transaction.2) crashed |>.map
            (AsyncDisk.model size (Record Value)).sync
      else none
  crashThenRecover_spec : ∀ (journal : List ℕ) (before after : Disk size (Record Value)),
    crashThenRecover journal before after ↔
      (AsyncDisk.model size (Record Value)).crashThenRecover
        (fun crashed recovered => recover journal crashed = some recovered) before after

/-- **Write-ahead data journaling.** Construct the protocol on the asynchronous disk model.
A transaction has an identifier, a finite list of whole data and metadata updates, and journal
slots. The normal program runs only when the transaction is available, and fails otherwise: the
journal (an explicit list of addresses) has no repeated address, the slots are consecutive in it,
one for the begin record, one for each payload record and one for the commit record, the home
addresses are distinct and none lies in the journal, and every slot is empty in every possible crash
outcome of the initial disk. It writes the begin and all payload records, synchronizes, writes the
commit record to the last slot, synchronizes, checkpoints all updates, synchronizes, then clears the
slots and synchronizes again. Writes to missing or out-of-range addresses fail. Recovery reads the
post-crash journal in its supplied order, failing if a read fails; it rejects a journal with a
repeated address or a replay address inside the journal, replays every matching begin/payload/commit
fragment in journal order and payload order, ignores incomplete or malformed fragments, and
synchronizes the replayed home writes; journal records are retained. Crash followed by recovery
means one crash, with no crash during recovery. No performance or atomicity theorem is asserted.

Source: R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, *Operating Systems: Three Easy Pieces*,
Arpaci-Dusseau Books, 2018, file-system crash consistency chapter,
https://pages.cs.wisc.edu/~remzi/OSTEP/. -/
noncomputable def writeAheadDataJournaling (size : ℕ) (Value : Type*) :
    DataJournalingModel size Value :=
  let recover (journal : List ℕ) (crashed : Disk size (Record Value)) :
      Option (Disk size (Record Value)) :=
    letI := Classical.propDecidable
    (readJournal size Value journal crashed).bind fun records =>
      let transactions := scan Value records
      if journal.Nodup ∧ ∀ transaction ∈ transactions,
          ∀ update ∈ transaction.2, update.home ∉ journal then
        execute size Value (transactions.flatMap fun transaction =>
          homeWrites Value transaction.2) crashed |>.map
            (AsyncDisk.model size (Record Value)).sync
      else none
  { run journal transaction disk :=
      letI := Classical.propDecidable
      if Available size Value journal transaction disk then
        execute size Value (transactionActions Value transaction) disk else none
    recover
    crashThenRecover journal before after :=
      (AsyncDisk.model size (Record Value)).crashThenRecover
        (fun crashed recovered => recover journal crashed = some recovered) before after
    run_spec _ _ _ := rfl
    recover_spec _ _ := rfl
    crashThenRecover_spec _ _ _ := Iff.rfl }

end Cslib.Hoare.AsyncDisk.Journaling
