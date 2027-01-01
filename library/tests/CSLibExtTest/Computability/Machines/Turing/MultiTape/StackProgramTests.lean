/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.Turing.MultiTape.StackProgram.Numbers

namespace CSLibExtTest.StackProgram

open Turing Cslib.Turing.MultiTapeTM.StackProgram

/- The number of ones of the input in binary, with a counter `true` and a scratch stack `false`. -/
private def lengthP : Prog Bool Unit := forInput 1 (incP true false) ;; emitAll true

private theorem exec_lengthP (n : ℕ) :
    ∃ T, Exec (List.replicate n true) ((Computability.encodeNat n).length + 1) lengthP
      (Store.init ()) T ∧ T.out = Computability.encodeNat n := by
  have h1 := exec_countGrid (K := Bool) (σ := Unit) (B := (Computability.encodeNat n).length + 1)
    (grid_ones n) (a := true) (t := false) (by simp) (S := Store.init ())
    (fun q => by simp [Store.init]) rfl rfl rfl le_rfl
  exact ⟨_, .seq h1 (exec_emitAll true h1.fits.2), by simp [Store.init]⟩

-- One compiled machine writes the length of its input in binary, in logarithmic space.
example : ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
    ∀ n, tm.Computes (List.replicate n true) (Computability.encodeNat n) ∧
      tm.RunsInSpace (List.replicate n true) (2 * (n.size + 2)) := by
  obtain ⟨k, State, hfin, tm, h⟩ := exists_machine lengthP ()
  refine ⟨k, State, hfin, tm, fun n => ?_⟩
  obtain ⟨T, h1, h2⟩ := exec_lengthP n
  simpa [h2] using h _ _ T h1

-- A program whose test never fails has no execution, so nothing is claimed about its machine.
example (B : ℕ) (S T : Store Bool Unit []) :
    ¬ Exec [] B (.loop (fun _ _ _ => true) skip) S T := by
  intro h
  generalize hp : (Prog.loop (fun _ _ _ => true) skip : Prog Bool Unit) = p at h
  induction h with
  | loopF _ hc => cases hp; simp [Store.eval] at hc
  | loopT _ _ _ _ _ ih => exact ih hp
  | _ => cases hp

-- Binary words, least significant bit first: successor, predecessor, and canonical forms.
example : incBits [true, true, false] = [false, false, true] := rfl
example : incBits [true, true] = [false, false, true] := rfl
example : decBits [false, false, true] = [true, true] := rfl
example : decBits [true] = [] := rfl
example : strip [false, true, false, false] = [false, true] := rfl
example : normBits [true, false] = [true, false, true] := rfl

end CSLibExtTest.StackProgram
