/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Games.ParityRecordWitnesses

namespace Cslib.ISequencesAndRecordsWanted

open Games ParityGame WinningStatistics Filter

private def game : ParityGame (Fin 2) where
  owner _ := .even
  Move _ _ := True
  priority v := if v = 0 then 4 else 2
  serial v := ⟨v, trivial⟩

private theorem positive (v : Fin 2) : 0 < game.priority v := by
  simp [game]
  split <;> decide

-- The first two visits to 4 have an intervening visit to 2.
private def play : PrefixPlay game where
  times := Set.univ
  initialSegment := fun _ _ _ _ ↦ Set.mem_univ _
  position t := if t.val = 1 then 1 else 0
  legal _ _ _ := trivial

private theorem allTimes (k : ℕ) : k ∈ play.times := Set.mem_univ _

private noncomputable def stats := i_sequences_and_records_wanted game _ rfl positive

private def priorities := ωSequence.mk fun k ↦ game.priority (play.position ⟨k, allTimes k⟩)

private theorem recurring : priorities.IsMaxInfOcc 4 := by
  have tailBound (k : ℕ) (hk : 2 ≤ k) : priorities k = 4 := by
    simp [priorities, play, game, show k ≠ 1 by omega]
  constructor
  · exact (eventually_atTop.mpr ⟨2, tailBound⟩).frequently
  · intro n hn
    obtain ⟨k, hk, he⟩ := frequently_atTop.mp hn 2
    exact he ▸ (tailBound k hk).le

-- The selected visits are distinct and belong to the prefix, even after a win.
private theorem win_after {m : ℕ} (h : stats.declared .even play m) : 4 < m := by
  obtain ⟨ht, w, _, hw⟩ := ((records_witness_i_sequences game positive play).1 m
    (fun k _ ↦ allTimes k)).2 h
  let f := fun i ↦ (⟨(w i).val, hw i⟩ : Fin m)
  have hf : Function.Injective f := fun _ _ e ↦ w.injective (Subtype.ext (congrArg Fin.val e))
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin, Fintype.card_fin] at hle
  rw [Fintype.card_fin] at ht
  omega

example : score (stats.history .even play 1) 4 < score (stats.history .even play 3) 4 ∧
    ∃ m, stats.declared .even play m := by
  obtain ⟨win, _, gain⟩ := (records_witness_i_sequences game positive play).2 allTimes 4
    (by decide) recurring
  have notYet : ¬ stats.declared .even play 2 := fun h ↦ (by decide : ¬ 4 < 2) (win_after h)
  refine ⟨(gain 0 2 (by decide) rfl rfl ?_ ?_).resolve_left notYet, win⟩
  · intro u hu hu'
    have : u = 1 := by omega
    subst u
    decide
  · intro u _
    change priorities u ≤ 4
    simp [priorities, play, game]
    split <;> decide

-- Consecutive visits to 4 still occur after declaration, but the score then stays fixed.
example : ∃ s, priorities s = 4 ∧ priorities (s + 1) = 4 ∧ stats.declared .even play (s + 1) ∧
    score (stats.history .even play (s + 1)) 4 = score (stats.history .even play (s + 2)) 4 := by
  obtain ⟨m, hm⟩ := ((records_witness_i_sequences game positive play).2 allTimes 4
    (by decide) recurring).1
  have hlt := win_after hm
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  refine ⟨s, ?_, ?_, hm, ?_⟩
  · simp [priorities, play, game, show s ≠ 1 by omega]
  · simp [priorities, play, game, show s ≠ 0 by omega]
  · have step := stats.history_step .even play ⟨s + 1, allTimes _⟩
    rw [ite_eq_right ((stats.declared_law ..).mp hm)] at step
    exact congrArg (fun r ↦ score r 4) step.symm

-- At threshold zero the empty marker still contributes nothing.
example : score (stats.history .even play 0) 0 = 0 := by
  rw [stats.history_zero]
  have hz := (WinRecord.eq_initial_iff (WinRecord.initial : game.WinRecord)).mp rfl
  simp [score, hz]

-- An entry of 2 can witness the singleton at time 1 with cutoff 2, but not with cutoff 3:
-- the next visit changes the suffix maximum. This record is a test input, not a history claim.
private def oneSlot : game.WinRecord where
  entry i := if i = 0 then 2 else 0
  entry_valid i := by
    split
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inl rfl

example : stats.TracksAt play 2 oneSlot (fun _ ↦ 1) 0 ∧
    ¬ stats.TracksAt play 3 oneSlot (fun _ ↦ 1) 0 := by
  constructor
  · let t : play.times := ⟨1, allTimes _⟩
    let w : Fin 1 ↪o play.times := OrderEmbedding.ofStrictMono (fun _ ↦ t) (by
      intro a b hab
      omega)
    refine ⟨t, w, rfl, by decide, rfl, (stats.iSequence_law ..).mpr ?_, fun _ ↦ le_rfl, ?_, ?_⟩
    · intro a b hab
      have hb : b.val < 1 := b.isLt
      omega
    · intro u hu hu'
      have h : 1 ≤ u.val := hu 0
      have : u = t := Subtype.ext (show u.val = 1 by omega)
      subst u
      exact le_rfl
    · intro j hj
      simp [oneSlot, hj.ne']
  · rintro ⟨p, w, he, _, _, _, hwp, hmax, _⟩
    have h : 4 ≤ 2 := hmax ⟨2, allTimes _⟩ (fun k ↦ (hwp k).trans (he.le.trans (by decide)))
      (by decide)
    omega

end Cslib.ISequencesAndRecordsWanted
