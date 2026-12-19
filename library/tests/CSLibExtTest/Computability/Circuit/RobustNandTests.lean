/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.RobustNand
import Mathlib.Tactic.NormNum

open Cslib.Circuits Cslib.Circuits.RobustNand

namespace RobustNandTests

private noncomputable def clipGate (x y : ℝ) := 1 - min 1 (max 0 (15 * (x + y - 3 / 2)))

-- Closest corners on opposite sides of the separating gap, including readings outside [0,1].
example : clipGate (4 / 3) (1 / 10) = 1 := by
  simpa [clipGate] using
    clipped_eq true false (x := 4 / 3) (y := 1 / 10) (by norm_num) (by norm_num)

example : clipGate (1 / 3) (11 / 10) = 1 := by
  simpa [clipGate] using
    clipped_eq false true (x := 1 / 3) (y := 11 / 10) (by norm_num) (by norm_num)

example : clipGate (2 / 3) (9 / 10) = 0 := by
  simpa [clipGate] using
    clipped_eq true true (x := 2 / 3) (y := 9 / 10) (by norm_num) (by norm_num)

-- The larger tolerance may not be substituted on the second pin: both readings here round to one.
example : round (2 / 3 : ℝ) = 1 ∧ clipGate (2 / 3) (2 / 3) = 1 := by
  norm_num [round_eq_iff, clipGate]

private noncomputable def gates : Bool → ℝ → ℝ → ℝ
  | false => fun x y => Real.sigmoid (120 * (3 / 2 - x - y))
  | true => clipGate

private theorem gates_ok (i : Bool) : Approximates (gates i) := by
  cases i with
  | false => exact approximates_sigmoid
  | true => exact approximates_clipped

-- Two layers, two activation choices. Both pins of the second gate read the first gate.
private def circuit : Circuit (signature Bool) 2 3 where
  program := (Program.empty.gate ⟨false, fun i => .input i⟩).gate ⟨true, fun _ => .gate 0⟩
  outputs := Fin.cases (.gate 1) (Fin.cases (.gate 0) (fun _ => .input 0))

-- On two ones, the first gate has a positive residual instead of the ideal zero.
-- Nevertheless the second gate restores one exactly; a primary input also survives as an output.
example (b : Fin 2 → Bool) (hb : ∀ i, b i = true) :
    let x := fun i => ((b i).toNat : ℝ)
    let v := circuit.eval (interpretation gates) x
    v 0 = 1 ∧ (0 < v 1 ∧ v 1 ≤ 1 / 10) ∧ v 2 = 1 := by
  intro x v
  have hbit : circuit.eval boolNand b 1 = false := by
    change (!(b 0 && b 1)) = false
    simp [hb]
  have hfirst := eval_close circuit gates_ok b 1
  rw [hbit] at hfirst
  change |v 1 - (Bool.toNat false : ℝ)| ≤ 1 / 10 at hfirst
  have hpos : 0 < v 1 := Real.sigmoid_pos _
  refine ⟨?_, ⟨hpos, ?_⟩, ?_⟩
  · change clipGate (v 1) (v 1) = 1
    simpa [clipGate] using clipped_eq false false (hfirst.trans (by norm_num)) hfirst
  · simpa [abs_of_pos hpos] using hfirst
  · change ((b 0).toNat : ℝ) = 1
    simp [hb]

-- Selecting the final gate computes conjunction, for every bit assignment.
example (b : Fin 2 → Bool) :
    |circuit.eval (interpretation gates) (fun i => (b i).toNat) 0 - (b 0 && b 1).toNat| ≤ 1 / 3 := by
  let out := circuit.comapOutputs (fun _ : Fin 1 => 0)
  have hc : out.Computes boolNand (single fun w => w 0 && w 1) := by
    intro w
    funext j
    change (!((!(w 0 && w 1)) && (!(w 0 && w 1)))) = (w 0 && w 1)
    cases w 0 && w 1 <;> rfl
  exact computes_close out gates_ok hc b

-- A gate-free circuit may project the same input twice; the error on both outputs is zero.
example (b : Fin 1 → Bool) (j : Fin 2) :
    (Circuit.wiring (signature Bool) (fun _ : Fin 2 => (0 : Fin 1))).eval
      (interpretation gates) (fun i => ((b i).toNat : ℝ)) j = (b 0).toNat := rfl

end RobustNandTests
