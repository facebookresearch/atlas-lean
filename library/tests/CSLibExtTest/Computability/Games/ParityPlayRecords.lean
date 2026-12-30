/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Games.ParityPlayRecords

namespace Cslib.ISequencesAndRecordsWanted

open Cslib.Games

private def loop : ParityGame (Fin 1) where
  owner _ := .even
  Move := Eq
  priority _ := 2
  serial v := ⟨v, rfl⟩

private theorem positive (v : Fin 1) : 0 < loop.priority v := by
  change 0 < 2
  decide

private def play : PrefixPlay loop where
  times := Set.univ
  initialSegment := fun _ _ _ _ ↦ Set.mem_univ _
  position _ := 0
  legal _ _ _ := rfl

private noncomputable def stats : WinningStatistics loop 1 positive :=
  i_sequences_and_records_wanted loop 1 (Fintype.card_fin 1) positive

-- The initial visit is processed in the transition from count zero to count one.
example : stats.history .even play 1 =
    ParityGame.WinRecord.initial.update .even 0 (positive 0) := by
  have h := stats.history_step .even play ⟨0, Set.mem_univ _⟩
  change stats.history .even play 1 = _ at h
  have he := (ParityGame.WinRecord.eq_initial_iff
    (ParityGame.WinRecord.initial : loop.WinRecord)).mp rfl
  rw [stats.history_zero, ite_eq_left (he _)] at h
  exact h

-- Even on a legal subsequent visit, a nonempty top slot prevents any update.
example (t : play.times) (ht : (stats.history .even play t.val).entry (Fin.last _) ≠ 0) :
    stats.history .even play (t.val + 1) = stats.history .even play t.val := by
  rw [stats.history_step, ite_eq_right ht]

end Cslib.ISequencesAndRecordsWanted
