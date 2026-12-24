/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Hoare.AsyncDiskJournaling

/-!
# Crash atomicity of write-ahead data journaling

For every crash point of one transaction's normal program, including crashes during recovery,
the state after recovery completes is either the pre-transaction or the post-transaction state.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.ComputerScience.JournalCrashAtomicityWanted

open Cslib.Hoare.AsyncDisk (Disk model)
open Cslib.Hoare.AsyncDisk.Journaling (Action Available Record Transaction execute
  homeWrites readJournal scan transactionActions writeAheadDataJournaling)

/-- **Crash atomicity of write-ahead data journaling.** A file system applies one transaction
$T$, a set of new contents for some data and metadata blocks, with the write-ahead data
journaling protocol: it writes the begin block and the new contents to the log and waits, writes
the single-sector commit block and waits, checkpoints the new contents to their home locations,
and, only once the checkpoint is durable, frees the transaction; recovery redoes every committed,
unfreed transaction in order. For every crash point of the normal program, and for every finite
sequence of crashes interrupting recovery, the state after a final complete recovery run is
either the state before $T$ or the state after $T$: in the first case every block outside
the journal reads its old contents, and in the second case every home block of $T$ reads its
new contents while every other block outside the journal reads its old contents. The statement
assumes $T$ is available on the initial disk, which is synchronized so the pre-transaction
state is definite, and that the journal holds no other transaction's records; crash points
of the normal program are its prefixes. Each interrupted recovery run crashes, rereads the
journal, and replays only a prefix of the scanned home writes; the final run crashes and
then replays every scanned home write and synchronizes. Freeing is modelled by clearing the
transaction's journal slots, which drops its committed fragment from recovery's scan, the same
effect on recovery as marking the transaction free in the journal superblock.

Source: R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, *Operating Systems: Three Easy Pieces*,
version 1.10, Chapter 42, "Crash Consistency: FSCK and Journaling",
https://pages.cs.wisc.edu/~remzi/OSTEP/file-journaling.pdf, Section 42.3. -/
theorem_wanted journalCrashAtomicity (size : ℕ) (Value : Type*) (journal : List ℕ)
    (t : Transaction Value) (before : Disk size (Record Value))
    (hAvail : Available size Value journal t before)
    (hSync : (model size (Record Value)).sync before = before)
    (hClean : ∀ address ∈ journal, address ∉ t.slots →
      ∀ crashed : Disk size (Record Value),
        (model size (Record Value)).crash before crashed →
        (model size (Record Value)).read crashed address = some .empty)
    (pre : List (Action Value)) (hPre : pre <+: transactionActions Value t)
    (mid : Disk size (Record Value)) (hMid : execute size Value pre before = some mid)
    (after : Disk size (Record Value))
    (hAfter : ∃ m : Disk size (Record Value),
      Relation.ReflTransGen
        (fun d d' => ∃ crashed : Disk size (Record Value),
          ∃ records : List (Record Value), ∃ p : List (Action Value),
          (model size (Record Value)).crash d crashed ∧
          readJournal size Value journal crashed = some records ∧
          journal.Nodup ∧
          (∀ txn ∈ scan Value records, ∀ update ∈ txn.2, update.home ∉ journal) ∧
          (p <+: ((scan Value records).flatMap fun txn => homeWrites Value txn.2)) ∧
          execute size Value p crashed = some d')
        mid m ∧
      ∃ crashed : Disk size (Record Value),
        (model size (Record Value)).crash m crashed ∧
        (writeAheadDataJournaling size Value).recover journal crashed = some after) :
    ((∀ update ∈ t.updates, (model size (Record Value)).read after update.home =
      (model size (Record Value)).read before update.home) ∨
    (∀ update ∈ t.updates, (model size (Record Value)).read after update.home =
      some (.contents update.kind update.value))) ∧
    ∀ address, address ∉ journal → (∀ update ∈ t.updates, update.home ≠ address) →
      (model size (Record Value)).read after address =
      (model size (Record Value)).read before address

end WantedExt.ComputerScience.JournalCrashAtomicityWanted
