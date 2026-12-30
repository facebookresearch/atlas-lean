/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.TuringMachine.PostTuringMachine

/-!
# Turing machines that halt on returning to the left end

A single-tape machine in this form works only to the right of a left-end symbol that it never
erases, and it halts exactly when its head first comes back to that symbol. The machines are
Mathlib's `Turing.TM0` machines, in which a step either writes a symbol or moves the head. The run
from the empty tape is recorded together with the head position, numbered from `0` at the start,
and the definition of a left-end halting machine is a list of properties of this run.
-/

public section

namespace Cslib.Decidability.LeftEndHalting

open Turing

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- **One step with the head position.** For a machine `M` and a pair `(c, p)` of a configuration
and the number `p` of the cell under the head, `stepPos M (c, p)` is `none` when the step
`Turing.TM0.step M c` is `none`, that is, when `M` has no transition from the state of `c` on the
scanned symbol. Otherwise it is the configuration `Turing.TM0.step M c` after the step, paired with
the new head position: `p - 1` after a move to the left, `p + 1` after a move to the right, and `p`
after a write.

Source: derived here. -/
def stepPos (M : TM0.Machine Γ Λ) (cp : TM0.Cfg Γ Λ × ℤ) : Option (TM0.Cfg Γ Λ × ℤ) :=
  (TM0.step M cp.1).map fun c => (c, cp.2 + match M cp.1.q cp.1.Tape.head with
    | some (_, TM0.Stmt.move Dir.left) => -1
    | some (_, TM0.Stmt.move Dir.right) => 1
    | _ => 0)

/-- The configurations of `stepPos M cp` are those of Mathlib's step `Turing.TM0.step M cp.1`. -/
theorem stepPos_map_fst (M : TM0.Machine Γ Λ) (cp : TM0.Cfg Γ Λ × ℤ) :
    (stepPos M cp).map Prod.fst = TM0.step M cp.1 := by
  simp [stepPos, Option.map_map, Function.comp_def]

/-- `stepPos M cp` is `none` exactly when `M` has no transition from the state of `cp.1` on the
scanned symbol. -/
theorem stepPos_eq_none_iff (M : TM0.Machine Γ Λ) (cp : TM0.Cfg Γ Λ × ℤ) :
    stepPos M cp = none ↔ M cp.1.q cp.1.Tape.head = none := by
  obtain ⟨⟨q, T⟩, p⟩ := cp
  simp [stepPos, TM0.step]

/-- If `M`, in the state of `cp.1` on the scanned symbol, enters `q` and moves the head to the left,
then `stepPos M cp` is the configuration in the state `q` with the head moved one cell to the left
on the tape (`Turing.Tape.move Dir.left`), paired with the head position `cp.2 - 1`. -/
theorem stepPos_of_move_left (M : TM0.Machine Γ Λ) (cp : TM0.Cfg Γ Λ × ℤ) (q : Λ)
    (h : M cp.1.q cp.1.Tape.head = some (q, TM0.Stmt.move Dir.left)) :
    stepPos M cp = some (⟨q, cp.1.Tape.move Dir.left⟩, cp.2 - 1) := by
  obtain ⟨⟨q₀, T⟩, p⟩ := cp
  simp only at h
  simp [stepPos, TM0.step, h, sub_eq_add_neg]

/-- If `M`, in the state of `cp.1` on the scanned symbol, enters `q` and moves the head to the
right, then `stepPos M cp` is the configuration in the state `q` with the head moved one cell to the
right on the tape (`Turing.Tape.move Dir.right`), paired with the head position `cp.2 + 1`. -/
theorem stepPos_of_move_right (M : TM0.Machine Γ Λ) (cp : TM0.Cfg Γ Λ × ℤ) (q : Λ)
    (h : M cp.1.q cp.1.Tape.head = some (q, TM0.Stmt.move Dir.right)) :
    stepPos M cp = some (⟨q, cp.1.Tape.move Dir.right⟩, cp.2 + 1) := by
  obtain ⟨⟨q₀, T⟩, p⟩ := cp
  simp only at h
  simp [stepPos, TM0.step, h]

/-- If `M`, in the state of `cp.1` on the scanned symbol, enters `q` and writes `a`, then
`stepPos M cp` is the configuration in the state `q` with `a` written in the scanned cell, paired
with the unchanged head position `cp.2`. -/
theorem stepPos_of_write (M : TM0.Machine Γ Λ) (cp : TM0.Cfg Γ Λ × ℤ) (q : Λ) (a : Γ)
    (h : M cp.1.q cp.1.Tape.head = some (q, TM0.Stmt.write a)) :
    stepPos M cp = some (⟨q, cp.1.Tape.write a⟩, cp.2) := by
  obtain ⟨⟨q₀, T⟩, p⟩ := cp
  simp only at h
  simp [stepPos, TM0.step, h]

/-- **The run from the empty tape.** `runFromEmpty M leftEnd n` is the configuration of `M` after
`n` steps from the empty tape, paired with the number of the cell under the head, or `none` when
the run halts in fewer than `n` steps: the `n`-th iterate (`Nat.iterate`) of `Option.bind` with
`stepPos M`, as in Mathlib's `StateTransition.EvalsTo`, started at the empty tape. The empty tape
holds `leftEnd` in cell `0` and the blank `default` in every other cell; the run starts in the
start state `default`, with the head on cell `0`, and cell numbers increase to the right.

Source: the ATLAS roadmap page *Turing machines that halt on returning to the left end*, for the
empty tape and the numbering of the cells. -/
def runFromEmpty (M : TM0.Machine Γ Λ) (leftEnd : Γ) (n : ℕ) : Option (TM0.Cfg Γ Λ × ℤ) :=
  (fun o => o.bind (stepPos M))^[n] (some (TM0.init [leftEnd], 0))

/-- After `0` steps, the run from the empty tape is the initial configuration of `M` on the tape
holding `leftEnd` in cell `0`, `Turing.TM0.init [leftEnd]`, paired with the head position `0`. -/
theorem runFromEmpty_zero (M : TM0.Machine Γ Λ) (leftEnd : Γ) :
    runFromEmpty M leftEnd 0 = some (TM0.init [leftEnd], 0) := by
  unfold runFromEmpty
  rfl

/-- After `n + 1` steps, the run from the empty tape is `stepPos M` applied to the configuration
and head position after `n` steps, and `none` when that is `none`. -/
theorem runFromEmpty_succ (M : TM0.Machine Γ Λ) (leftEnd : Γ) (n : ℕ) :
    runFromEmpty M leftEnd (n + 1) = (runFromEmpty M leftEnd n).bind (stepPos M) := by
  unfold runFromEmpty
  exact Function.iterate_succ_apply' _ _ _

/-- **Left-end halting machines.** A machine `M` with a finite set `Λ` of states, a finite tape
alphabet `Γ` whose blank is `default`, a left-end symbol `leftEnd` other than the blank and a
state `qf` is *left-end halting* with halting state `qf` when its run from the empty tape
(`runFromEmpty`) has the following properties.

1. The head never moves to the left of cell `0`, and `M` never writes `leftEnd` and never
   writes in cell `0`, so that cell `0` holds `leftEnd` throughout the run and no other cell
   does.
2. `M` has no transition in the state `qf`, and the start state `default` is not `qf`. The
   run halts, if at all, in the state `qf`, and its state after `n + 1` steps is `qf` exactly
   when the head is then in cell `0` and was not in cell `0` after any of the steps `1` to `n`;
   that is, the run enters `qf` at the step that first brings the head back to cell `0`, and at
   no other step.

Source: the ATLAS roadmap page *Turing machines that halt on returning to the left end*, for
the definition in this form, with the name, and the start of the head on cell `0`, chosen there.
The assumptions it collects are those of H. G. Demirci, M. Hirvensalo, K. Reinhardt,
A. C. C. Say and A. Yakaryılmaz, “Alternating, private alternating, and quantum alternating
realtime automata”, Logical Methods in Computer Science 15(3), 2019, paper 22,
doi:10.23638/LMCS-15(3:22)2019, read as arXiv:1407.0334v5 with its pagination: the proof of
Theorem 2.1, p. 22:4 (the semi-infinite tape with cells numbered from `0`, the start symbol in
cell `0` that is never overwritten, and the final step as the first return of the head to
cell `0`, in a unique halting state). -/
structure IsLeftEndHalting (M : TM0.Machine Γ Λ) (leftEnd : Γ) (qf : Λ) : Prop where
  /-- The tape alphabet is finite. -/
  finite_alphabet : Finite Γ
  /-- The set of states is finite. -/
  finite_states : Finite Λ
  /-- The left-end symbol is not the blank. -/
  leftEnd_ne_blank : leftEnd ≠ default
  /-- The machine has no transition in the halting state. -/
  halt_no_transition : ∀ a, M qf a = none
  /-- The start state is not the halting state. -/
  start_ne_halt : (default : Λ) ≠ qf
  /-- The head never moves to the left of cell `0`. -/
  head_nonneg : ∀ n c p, runFromEmpty M leftEnd n = some (c, p) → 0 ≤ p
  /-- The machine never writes the left-end symbol. -/
  never_writes_leftEnd : ∀ n c p q, runFromEmpty M leftEnd n = some (c, p) →
    M c.q c.Tape.head ≠ some (q, TM0.Stmt.write leftEnd)
  /-- The machine never writes in cell `0`. -/
  never_writes_at_zero : ∀ n c q a, runFromEmpty M leftEnd n = some (c, 0) →
    M c.q c.Tape.head ≠ some (q, TM0.Stmt.write a)
  /-- The run halts, if at all, in the halting state. -/
  halts_in_halt : ∀ n c p, runFromEmpty M leftEnd n = some (c, p) →
    M c.q c.Tape.head = none → c.q = qf
  /-- The state after `n + 1` steps is the halting state exactly when the head is then in
  cell `0` for the first time since the start. -/
  halt_iff_first_return : ∀ n c p, runFromEmpty M leftEnd (n + 1) = some (c, p) →
    (c.q = qf ↔ p = 0 ∧ ∀ j, 1 ≤ j → j ≤ n →
      ∀ c' p', runFromEmpty M leftEnd j = some (c', p') → p' ≠ 0)

/-- **Cell `0` holds the left-end symbol throughout.** Along the run from the empty tape of a
left-end halting machine `M` with left-end symbol `leftEnd`, cell `0` holds `leftEnd` and no other
cell does: if the run is in the configuration `c` with the head on cell `p` after `n` steps, then
the cell `k`, at offset `k - p` from the head (`Turing.Tape.nth`), holds `leftEnd` exactly when
`k = 0`.

Source: the ATLAS roadmap page *Turing machines that halt on returning to the left end*. -/
theorem IsLeftEndHalting.nth_eq_leftEnd_iff {M : TM0.Machine Γ Λ} {leftEnd : Γ} {qf : Λ}
    (h : IsLeftEndHalting M leftEnd qf) (n : ℕ) (c : TM0.Cfg Γ Λ) (p : ℤ)
    (hrun : runFromEmpty M leftEnd n = some (c, p)) (k : ℤ) :
    c.Tape.nth (k - p) = leftEnd ↔ k = 0 := by
  induction n generalizing c p k with
  | zero =>
    rw [runFromEmpty_zero] at hrun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrun)
    rw [sub_zero]
    change (Tape.mk₁ [leftEnd]).nth k = leftEnd ↔ k = 0
    rcases k with (_ | m) | m
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · have hd : (Tape.mk₁ [leftEnd]).nth (Int.ofNat (m + 1)) = default := rfl
      rw [hd]
      exact ⟨fun h' => absurd h'.symm h.leftEnd_ne_blank, fun h' => by cases h'⟩
    · have hd : (Tape.mk₁ [leftEnd]).nth (Int.negSucc m) = default := rfl
      rw [hd]
      exact ⟨fun h' => absurd h'.symm h.leftEnd_ne_blank, fun h' => by cases h'⟩
  | succ n ih =>
    rw [runFromEmpty_succ] at hrun
    rcases hprev : runFromEmpty M leftEnd n with _ | ⟨c₀, p₀⟩
    · rw [hprev] at hrun
      exact absurd hrun (by simp)
    · rw [hprev, Option.bind_some] at hrun
      rcases hM : M c₀.q c₀.Tape.head with _ | ⟨q, d | a⟩
      · rw [(stepPos_eq_none_iff M (c₀, p₀)).2 hM] at hrun
        exact absurd hrun (by simp)
      · cases d
        · rw [stepPos_of_move_left M (c₀, p₀) q hM] at hrun
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrun)
          dsimp only
          rw [Tape.move_left_nth, show k - (p₀ - 1) - 1 = k - p₀ by omega]
          exact ih c₀ p₀ hprev k
        · rw [stepPos_of_move_right M (c₀, p₀) q hM] at hrun
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrun)
          dsimp only
          rw [Tape.move_right_nth, show k - (p₀ + 1) + 1 = k - p₀ by omega]
          exact ih c₀ p₀ hprev k
      · rw [stepPos_of_write M (c₀, p₀) q a hM] at hrun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrun)
        dsimp only
        rw [Tape.write_nth]
        split_ifs with hk
        · have ha : a ≠ leftEnd := fun ha =>
            h.never_writes_leftEnd n c₀ p₀ q hprev (by rw [← ha]; exact hM)
          have hp : p₀ ≠ 0 := fun hp0 =>
            h.never_writes_at_zero n c₀ q a (by rw [← hp0]; exact hprev) hM
          exact ⟨fun h' => absurd h' ha, fun hk0 => absurd (by omega : p₀ = 0) hp⟩
        · exact ih c₀ p₀ hprev k

/-- **Halting after exactly `n` steps.** For a machine `M`, a left-end symbol `leftEnd` and a state
`qf`, `HaltsAfter M leftEnd qf n` says that the run of `M` from the empty tape (`runFromEmpty`) is
in the state `qf` after `n` steps. For a left-end halting machine with halting state `qf`
(`IsLeftEndHalting`), this is what it means to *halt after exactly `n` steps*.

Source: the ATLAS roadmap page *Turing machines that halt on returning to the left end*. -/
def HaltsAfter (M : TM0.Machine Γ Λ) (leftEnd : Γ) (qf : Λ) (n : ℕ) : Prop :=
  ∃ c p, runFromEmpty M leftEnd n = some (c, p) ∧ c.q = qf

/-- `HaltsAfter M leftEnd qf n` holds exactly when the run from the empty tape has a configuration
after `n` steps whose state is `qf`. -/
theorem haltsAfter_iff (M : TM0.Machine Γ Λ) (leftEnd : Γ) (qf : Λ) (n : ℕ) :
    HaltsAfter M leftEnd qf n ↔ ∃ c p, runFromEmpty M leftEnd n = some (c, p) ∧ c.q = qf := by
  unfold HaltsAfter
  exact Iff.rfl

end Cslib.Decidability.LeftEndHalting
