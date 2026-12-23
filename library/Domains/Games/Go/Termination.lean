/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.PlayoutBackend
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! The finite progress argument was compared with H0mework's HistoryKernel /
CriticalKomi.Termination at revision 5190af978f01c121d50244e34ce538c3b5054f44.
This proof uses our rectangular, exact-board, newest-first history and includes
resignation. No H0mework source or compiled theorem is imported. -/
namespace Go

instance : Fintype Color := Fintype.ofList [.black, .white] (by
  intro c; cases c <;> simp)

namespace State
variable {rows cols : Nat}

def unseenBoards (s : State rows cols) : Finset (Board rows cols) :=
  Finset.univ.filter fun b => ¬ ∃ previous ∈ s.history, previous.board = b

@[simp] theorem mem_unseenBoards (s : State rows cols) (b : Board rows cols) :
    b ∈ s.unseenBoards ↔ ¬ ∃ previous ∈ s.history, previous.board = b := by
  simp [unseenBoards]

/-- Each fresh board spends two units; the remaining pass phase spends one.
Agreement protocols are deliberately outside the termination theorem. -/
def terminationRank (s : State rows cols) : Nat :=
  match s.phase with
  | .playing => 2 * s.unseenBoards.card + if s.consecutivePasses = 0 then 2 else 1
  | _ => 0

theorem terminationRank_pos (s : State rows cols) (playing : s.phase = .playing) :
    0 < s.terminationRank := by
  simp only [terminationRank, playing]
  split <;> omega

/-- The exact next visible state and history before terminal scoring. -/
def pushed (s : State rows cols) (b : Board rows cols) (prisoners : Prisoners)
    (pass : Bool) : State rows cols :=
  { s with
    board := b
    toMove := s.toMove.other
    consecutivePasses := if pass then s.consecutivePasses + 1 else 0,
    prisoners := prisoners, proposal := none,
    history := {
      board := b
      toMove := s.toMove.other
      stoneMover := if pass then none else some s.toMove } :: s.history }

theorem advance_stone_sanko (s : State rows cols) (b : Board rows cols) (p : Prisoners) :
    s.advance Rules.sanko b p false = s.pushed b p false := by
  simp [advance, Rules.sanko, pushed]

theorem advance_pass_sanko (s : State rows cols) :
    s.advance Rules.sanko s.board s.prisoners true =
      if 2 ≤ s.consecutivePasses + 1 then
        (s.pushed s.board s.prisoners true).closePlay Rules.sanko
      else s.pushed s.board s.prisoners true := by
  simp [advance, Rules.sanko, pushed]
  split <;> rfl

theorem pushed_unseen_subset (s : State rows cols) (b : Board rows cols)
    (p : Prisoners) (pass : Bool) :
    (s.pushed b p pass).unseenBoards ⊆ s.unseenBoards := by
  intro board unseen
  rw [mem_unseenBoards] at unseen ⊢
  intro repeated
  obtain ⟨previous, member, equal⟩ := repeated
  exact unseen ⟨previous, List.mem_cons_of_mem _ member, equal⟩

theorem pushed_board_seen (s : State rows cols) (b : Board rows cols)
    (p : Prisoners) (pass : Bool) : b ∉ (s.pushed b p pass).unseenBoards := by
  rw [mem_unseenBoards]
  intro unseen
  exact unseen ⟨_, List.mem_cons_self, rfl⟩

theorem pushed_unseen_lt (s : State rows cols) (b : Board rows cols)
    (p : Prisoners) (fresh : b ∈ s.unseenBoards) :
    (s.pushed b p false).unseenBoards.card < s.unseenBoards.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨s.pushed_unseen_subset b p false, ?_⟩
  intro equal
  rw [← equal] at fresh
  exact s.pushed_board_seen b p false fresh

theorem stone_step_facts {s t : State rows cols} {p : Point rows cols}
    (step : s.play? Rules.sanko (.place p) = some t) :
    s.phase = .playing ∧ ∃ b prisoners,
      t = s.pushed b prisoners false ∧ b ∈ s.unseenBoards := by
  cases phase : s.phase with
  | agreement => simp [play?, phase] at step
  | finished o => simp [play?, phase] at step
  | playing =>
      cases result : s.stoneResult? Rules.sanko p with
      | none => simp [play?, phase, result] at step
      | some pair =>
          obtain ⟨b, prisoners⟩ := pair
          by_cases repeated : s.repetitionForbidden Rules.sanko b s.toMove.other true
          · simp [play?, phase, result, repeated] at step
          · simp [play?, phase, result, repeated] at step
            refine ⟨rfl, b, prisoners, ?_, ?_⟩
            · simpa only [advance_stone_sanko] using step.symm
            · rw [mem_unseenBoards]
              simpa only [repetitionForbidden, Rules.sanko] using repeated

theorem stone_step_rank_lt {s t : State rows cols} {p : Point rows cols}
    (step : s.play? Rules.sanko (.place p) = some t) :
    t.terminationRank < s.terminationRank := by
  obtain ⟨playing, b, prisoners, target, fresh⟩ := stone_step_facts step
  have cardLt := s.pushed_unseen_lt b prisoners fresh
  rw [target]
  have targetPlaying : (s.pushed b prisoners false).phase = .playing := playing
  have targetPasses : (s.pushed b prisoners false).consecutivePasses = 0 := rfl
  simp only [terminationRank, targetPlaying, playing, targetPasses, ite_true]
  split <;> omega

theorem pass_step_rank_lt {s t : State rows cols}
    (step : s.play? Rules.sanko .pass = some t) :
    t.terminationRank < s.terminationRank := by
  cases phase : s.phase with
  | agreement => simp [play?, phase] at step
  | finished o => simp [play?, phase] at step
  | playing =>
      have generated : s.advance Rules.sanko s.board s.prisoners true = t := by
        simpa [play?, phase, Rules.sanko] using step
      rw [← generated, advance_pass_sanko]
      by_cases ends : 2 ≤ s.consecutivePasses + 1
      · rw [ite_eq_left ends]
        simpa only [closePlay, Rules.sanko, terminationRank] using s.terminationRank_pos phase
      · rw [ite_eq_right ends]
        have passes : s.consecutivePasses = 0 := by omega
        have cardLe := Finset.card_le_card (s.pushed_unseen_subset s.board s.prisoners true)
        have targetPlaying : (s.pushed s.board s.prisoners true).phase = .playing := phase
        have targetPasses : (s.pushed s.board s.prisoners true).consecutivePasses = 1 := by
          simp [pushed, passes]
        simp only [terminationRank, targetPlaying, phase, passes, targetPasses,
          ite_true, Nat.one_ne_zero, ite_false]
        omega

theorem resign_step_rank_lt {s t : State rows cols}
    (step : s.play? Rules.sanko .resign = some t) :
    t.terminationRank < s.terminationRank := by
  cases phase : s.phase with
  | agreement => simp [play?, phase] at step
  | finished o => simp [play?, phase] at step
  | playing =>
      simp [play?, phase] at step
      rw [← step]
      simpa only [terminationRank] using s.terminationRank_pos phase

theorem sanko_step_rank_lt {s t : State rows cols} {m : Move rows cols}
    (step : s.play? Rules.sanko m = some t) :
    t.terminationRank < s.terminationRank := by
  cases m with
  | place p => exact stone_step_rank_lt step
  | pass => exact pass_step_rank_lt step
  | resign => exact resign_step_rank_lt step

/-- Reverse-oriented legal successors for well-founded recursive arguments. -/
def SankoSuccessor (t s : State rows cols) : Prop :=
  ∃ m, s.play? Rules.sanko m = some t

theorem sanko_wellFounded : WellFounded (SankoSuccessor (rows := rows) (cols := cols)) := by
  apply Subrelation.wf (r := (measure terminationRank).rel)
  · intro t s step
    obtain ⟨m, legal⟩ := step
    exact sanko_step_rank_lt legal
  · exact (measure terminationRank).wf

/-- All legal infinite executions are impossible for this exact PSK play-out
instance, including malformed setup histories and zero-size boards. -/
theorem sanko_no_infinite (run : (Rules.sanko.playoutSpec rfl rows cols).InfiniteExecution) :
    False := by
  have bound : ∀ n, (run.state n).terminationRank + n ≤ (run.state 0).terminationRank := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have progress := sanko_step_rank_lt (run.legal n)
        omega
  have impossible := bound ((run.state 0).terminationRank + 1)
  omega

end State
end Go
