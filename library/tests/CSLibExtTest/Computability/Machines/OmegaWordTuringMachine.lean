/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Machines.OmegaWordTuringMachine

/-!
# Tests for nondeterministic Turing machines accepting infinite words

* On every input word, the one-state machine over `Unit` that always moves right has a complete,
  non-oscillating run; with all states accepting, it accepts and Büchi-accepts every word.
* For every set of states, the machine with no transitions accepts no word, and the machine that
  does not move neither accepts nor Büchi-accepts any word; the runs of the machine that does not
  move are oscillating.
* A left move on the first cell leaves the head there.
* The input alphabet `Unit` of the right mover is finite.
-/

namespace Cslib

open _root_.Turing (Dir)
open Cslib.Turing.SingleTapeTM.FoldedTape (HalfCfg advance)
open OmegaTuringMachine

/-- The one-state machine over `Unit` that rewrites the scanned symbol and moves right. -/
private def rightMover : OmegaTuringMachine Unit Unit Unit where
  finite_state := inferInstance
  finite_tape := inferInstance
  input := Function.Embedding.refl Unit
  init := ()
  transitions q γ := {(q, γ, some .right)}

/-- The one-state machine over `Unit` with no transitions. -/
private def stuck : OmegaTuringMachine Unit Unit Unit where
  finite_state := inferInstance
  finite_tape := inferInstance
  input := Function.Embedding.refl Unit
  init := ()
  transitions _ _ := ∅

/-- The run of the right mover, with its head on cell `k` at step `k`. -/
private def rightRun : ℕ → HalfCfg Unit Unit := fun k => ⟨(), k, fun _ => ()⟩

/-- The right mover's run is a run on every input word. -/
private theorem rightRun_isRun (w : ωSequence Unit) : rightMover.IsRun w rightRun :=
  isRun_iff.mpr ⟨rfl, fun _ =>
    step_iff.mpr ⟨(), some .right, Set.mem_singleton _, rfl, funext fun _ => rfl⟩⟩

/-- The right mover's run is complete. -/
private theorem rightRun_isComplete : IsComplete rightRun :=
  isComplete_iff.mpr fun n => ⟨n, le_rfl⟩

/-- The right mover's run is not oscillating. -/
private theorem rightRun_not_isOscillating : ¬IsOscillating rightRun := by
  -- The head is on cell `i` at step `i` only.
  rw [isOscillating_iff]
  rintro ⟨i, hi⟩
  obtain ⟨m, hm, hmi⟩ := hi (i + 1)
  have : m = i := hmi
  omega

/-- With all states accepting, the right mover accepts every word. -/
private theorem mem_acceptedLanguage_rightMover (w : ωSequence Unit) :
    w ∈ rightMover.acceptedLanguage Set.univ :=
  mem_acceptedLanguage_iff.mpr ⟨rightRun, rightRun_isRun w, rightRun_isComplete,
    rightRun_not_isOscillating, fun _ => Set.mem_univ _⟩

/-- With all states accepting, the right mover Büchi-accepts every word. -/
private theorem mem_buchiLanguage_rightMover (w : ωSequence Unit) :
    w ∈ rightMover.buchiLanguage Set.univ := by
  refine mem_buchiLanguage_iff.mpr ⟨rightRun, rightRun_isRun w, rightRun_isComplete,
    rightRun_not_isOscillating, ?_⟩
  have h : {k | (rightRun k).state ∈ (Set.univ : Set Unit)} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Set.mem_univ _
  rw [h]
  exact Set.infinite_univ

/-- For every set of states, the machine with no transitions accepts no word. -/
private theorem not_mem_acceptedLanguage_stuck (w : ωSequence Unit) (F : Set Unit) :
    w ∉ stuck.acceptedLanguage F := by
  -- A run would need a first step, and the machine has none.
  rw [mem_acceptedLanguage_iff]
  rintro ⟨r, hr, _⟩
  obtain ⟨_, _, h, _⟩ := step_iff.mp ((isRun_iff.mp hr).2 0)
  exact h

/-- The one-state machine over `Unit` whose only move rewrites the scanned symbol and keeps the head
in place. -/
private def stayer : OmegaTuringMachine Unit Unit Unit where
  finite_state := inferInstance
  finite_tape := inferInstance
  input := Function.Embedding.refl Unit
  init := ()
  transitions q γ := {(q, γ, none)}

/-- Every run of the machine that never moves keeps its head on the first cell. -/
private theorem stayer_pos {w : ωSequence Unit} {r : ℕ → HalfCfg Unit Unit}
    (hr : stayer.IsRun w r) (k : ℕ) : (r k).pos = 0 := by
  obtain ⟨h0, hstep⟩ := isRun_iff.mp hr
  induction k with
  | zero => rw [h0]
  | succ k ih =>
    obtain ⟨γ, d, hmem, hpos, -⟩ := step_iff.mp (hstep k)
    have hd : d = none := (Prod.ext_iff.mp (Prod.ext_iff.mp hmem).2).2
    rw [hpos, hd, ih]
    rfl

/-- For every set of states, the machine that never moves neither accepts nor Büchi-accepts any
word. -/
private theorem not_mem_languages_stayer (w : ωSequence Unit) (F : Set Unit) :
    w ∉ stayer.acceptedLanguage F ∧ w ∉ stayer.buchiLanguage F := by
  -- Its runs stay on the first cell, so they are not complete.
  constructor
  · rw [mem_acceptedLanguage_iff]
    rintro ⟨r, hr, hc, -⟩
    obtain ⟨k, hk⟩ := isComplete_iff.mp hc 1
    rw [stayer_pos hr k] at hk
    exact absurd hk (by decide)
  · rw [mem_buchiLanguage_iff]
    rintro ⟨r, hr, hc, -⟩
    obtain ⟨k, hk⟩ := isComplete_iff.mp hc 1
    rw [stayer_pos hr k] at hk
    exact absurd hk (by decide)

/-- Every run of the machine that never moves is oscillating. -/
private theorem stayer_isOscillating {w : ωSequence Unit} {r : ℕ → HalfCfg Unit Unit}
    (hr : stayer.IsRun w r) : IsOscillating r :=
  isOscillating_iff.mpr ⟨0, fun n => ⟨n, le_rfl, stayer_pos hr n⟩⟩

/-- For every set of states, the machine that never moves neither accepts nor Büchi-accepts the
word, and its runs are oscillating. -/
example (w : ωSequence Unit) (F : Set Unit) (r : ℕ → HalfCfg Unit Unit) (hr : stayer.IsRun w r) :
    w ∉ stayer.acceptedLanguage F ∧ w ∉ stayer.buchiLanguage F ∧ IsOscillating r :=
  ⟨(not_mem_languages_stayer w F).1, (not_mem_languages_stayer w F).2, stayer_isOscillating hr⟩

/-- A left move on the first cell leaves the head there. -/
example : advance 0 (some Dir.left) = 0 := rfl

/-- With all states accepting, the right mover accepts and Büchi-accepts every input word over
`Unit`, and the machine with no transitions accepts none. -/
example (w : ωSequence Unit) : w ∈ rightMover.acceptedLanguage Set.univ ∧
    w ∈ rightMover.buchiLanguage Set.univ ∧ w ∉ stuck.acceptedLanguage Set.univ :=
  ⟨mem_acceptedLanguage_rightMover w, mem_buchiLanguage_rightMover w,
    not_mem_acceptedLanguage_stuck w _⟩

/-- The input alphabet `Unit` of the right mover is finite. -/
example : Finite Unit := rightMover.finite_input

end Cslib
