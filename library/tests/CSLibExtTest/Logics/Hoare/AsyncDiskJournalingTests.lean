/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Hoare.AsyncDiskJournaling

/-! # Regressions for write-ahead data journaling on the asynchronous disk model -/

set_option autoImplicit false

namespace Cslib.Hoare.AsyncDisk.Journaling.Tests

-- A complete begin/payload/commit fragment is one completed transaction, with its update.
example {Value : Type*} (u : Update Value) :
    scan Value [.begin 1, .payload 1 u, .commit 1] = [(1, [u])] :=
  rfl

-- An unfinished fragment, a payload of another transaction and a commit with no open fragment
-- are ignored, and a new begin record discards the unfinished fragment.
example {Value : Type*} (u : Update Value) :
    scan Value [.begin 1, .payload 1 u] = [] ∧
      scan Value [.begin 1, .payload 2 u, .commit 1] = [] ∧
      scan Value [.begin 1, .payload 1 u, .begin 2, .commit 2] = [(2, [])] :=
  ⟨rfl, rfl, rfl⟩

private def update : Update ℕ := ⟨3, .data, 7⟩

-- The normal program pairs the slots with the begin record and the payload records, stopping at the
-- shorter list, and writes the commit record to the last slot.
example : transactionActions ℕ ⟨1, [update], [0, 1, 2]⟩ =
    [.write 0 (.begin 1), .write 1 (.payload 1 update), .sync, .write 2 (.commit 1), .sync,
      .write 3 (.contents .data 7), .sync, .write 0 .empty, .write 1 .empty, .write 2 .empty,
      .sync] :=
  rfl

-- With no slots, nothing is paired and the commit record goes to address `0`.
example : transactionActions ℕ ⟨1, [update], []⟩ =
    [.sync, .write 0 (.commit 1), .sync, .write 3 (.contents .data 7), .sync, .sync] :=
  rfl

-- A synced disk whose journal slots `0`, `1` and `2` are empty and whose home address `3` holds
-- `5`.
private def fresh : Disk 4 (Record ℕ) :=
  sync fun i => if i = 3 then some ⟨.contents .data 5, ∅⟩ else some ⟨.empty, ∅⟩

-- On that disk the transaction is available, and its normal program leaves the new contents at home
-- address `3` and `empty` in every slot.
example : ((writeAheadDataJournaling 4 ℕ).run [0, 1, 2] ⟨1, [update], [0, 1, 2]⟩ fresh).map
    (fun disk => (read disk 0, read disk 1, read disk 2, read disk 3)) =
      some (some .empty, some .empty, some .empty, some (.contents .data 7)) := by
  have havailable : Available 4 ℕ [0, 1, 2] ⟨1, [update], [0, 1, 2]⟩ fresh := by
    refine ⟨by decide, List.infix_refl _, rfl, by decide, by decide, ?_⟩
    intro address haddress crashed hcrash
    obtain rfl := (crash_sync_iff _ crashed).mp hcrash
    simp only [List.mem_cons, List.not_mem_nil, or_false] at haddress
    rcases haddress with rfl | rfl | rfl <;> rfl
  rw [(writeAheadDataJournaling 4 ℕ).run_spec]
  exact congrArg (Option.map _) (ite_eq_left havailable)

-- The normal program fails on an unavailable transaction: on a journal that lists an address twice,
-- and with two slots for one update.
example : (writeAheadDataJournaling 4 ℕ).run [0, 0, 1, 2] ⟨1, [update], [0, 1, 2]⟩ fresh = none ∧
    (writeAheadDataJournaling 4 ℕ).run [0, 1, 2] ⟨1, [update], [0, 1]⟩ fresh = none := by
  constructor
  · rw [(writeAheadDataJournaling 4 ℕ).run_spec]
    exact ite_eq_right fun h => absurd h.1 (by decide)
  · rw [(writeAheadDataJournaling 4 ℕ).run_spec]
    exact ite_eq_right fun h => absurd h.2.2.1 (by decide)

-- A crashed disk whose journal slots `0`, `1` and `2` hold one committed transaction that writes
-- `7` at home address `3`, which still holds `5`.
private def journaled : Disk 4 (Record ℕ) := fun i =>
  if i = 0 then some ⟨.begin 1, ∅⟩
  else if i = 1 then some ⟨.payload 1 update, ∅⟩
  else if i = 2 then some ⟨.commit 1, ∅⟩
  else some ⟨.contents .data 5, ∅⟩

-- Recovery replays the committed update at its home address and keeps the journal records.
example : ((writeAheadDataJournaling 4 ℕ).recover [0, 1, 2] journaled).map
    (fun disk => (read disk 0, read disk 1, read disk 2, read disk 3)) =
      some (some (.begin 1), some (.payload 1 update), some (.commit 1),
        some (.contents .data 7)) := by
  have hok : [0, 1, 2].Nodup ∧ ∀ transaction ∈ [((1 : ℕ), [update])],
      ∀ u ∈ transaction.2, u.home ∉ [0, 1, 2] := by
    decide
  rw [(writeAheadDataJournaling 4 ℕ).recover_spec]
  exact congrArg (Option.map _) (ite_eq_left hok)

-- Recovery rejects a journal that lists an address twice.
example : (writeAheadDataJournaling 4 ℕ).recover [0, 0, 1, 2] journaled = none := by
  have hbad : ¬ ([0, 0, 1, 2].Nodup ∧ ∀ transaction ∈ [((1 : ℕ), [update])],
      ∀ u ∈ transaction.2, u.home ∉ [0, 0, 1, 2]) := by
    decide
  rw [(writeAheadDataJournaling 4 ℕ).recover_spec]
  exact ite_eq_right hbad

-- A crash of the synced journaled disk leaves it as it is, so crash followed by recovery has a
-- result, and every result keeps the journal records and holds `7` at home address `3`.
example :
    (∃ after, (writeAheadDataJournaling 4 ℕ).crashThenRecover [0, 1, 2] (sync journaled) after) ∧
      ∀ after, (writeAheadDataJournaling 4 ℕ).crashThenRecover [0, 1, 2] (sync journaled) after →
        (read after 0, read after 1, read after 2, read after 3) =
          (some (.begin 1), some (.payload 1 update), some (.commit 1),
            some (.contents .data 7)) := by
  have hok : [0, 1, 2].Nodup ∧ ∀ transaction ∈ [((1 : ℕ), [update])],
      ∀ u ∈ transaction.2, u.home ∉ [0, 1, 2] := by
    decide
  have hreplay : ((writeAheadDataJournaling 4 ℕ).recover [0, 1, 2] (sync journaled)).map
      (fun disk => (read disk 0, read disk 1, read disk 2, read disk 3)) =
        some (some (.begin 1), some (.payload 1 update), some (.commit 1),
          some (.contents .data 7)) := by
    rw [(writeAheadDataJournaling 4 ℕ).recover_spec]
    exact congrArg (Option.map _) (ite_eq_left hok)
  refine ⟨?_, fun after h => ?_⟩
  · obtain ⟨after, hafter, -⟩ := Option.map_eq_some_iff.mp hreplay
    exact ⟨after, ((writeAheadDataJournaling 4 ℕ).crashThenRecover_spec _ _ _).mpr
      ⟨sync journaled, (crash_sync_iff journaled _).mpr rfl, hafter⟩⟩
  · obtain ⟨crashed, hcrash, hrecover⟩ :=
      ((writeAheadDataJournaling 4 ℕ).crashThenRecover_spec _ _ _).mp h
    obtain rfl := (crash_sync_iff journaled crashed).mp hcrash
    have hafter : (writeAheadDataJournaling 4 ℕ).recover [0, 1, 2] (sync journaled) = some after :=
      hrecover
    rw [hafter] at hreplay
    exact Option.some.inj hreplay

end Cslib.Hoare.AsyncDisk.Journaling.Tests
