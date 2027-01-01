/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Motifs.Plateau
import Mathlib.Tactic.NormNum

/-! # Endpoints of the plateau criterion -/

namespace Cslib.Bioinformatics.Motifs.PWM.PlateauTest

open GoodWord MathlibExt.Probability.FiniteDist

private theorem law : IsDist (fun _ : Unit => (1 : ℝ)) := by
  constructor <;> simp

/-- A negative nonintegral entry rounds towards minus infinity, not towards zero. -/
example : floorGrid (fun (_ : Fin 1) (_ : Unit) => (-1 / 2 : ℝ)) 1 0 () = -1 := by
  have h : ⌊(-1 / 2 : ℝ)⌋ = -1 := by rw [Int.floor_eq_iff]; norm_num
  simp [floorGrid, floorEntries, h]

/-- A zero-column grid has no error, even at the attainable threshold zero. -/
example (M : Fin 0 → Unit → ℝ) :
    tail (fun _ => 1) M 0 = pValue (fun _ => 1) (floorEntries M 2) 0 := by
  have h := (plateauCriterion M law).2.2.1 2 0 (by norm_num)
    (by simp [gridError, best])
  simpa using h.2

/-- A half-unit score and zero have the same mass in `[0,1)` despite different scores. -/
example :
    let M := fun (_ : Fin 1) (_ : Unit) => (1 / 2 : ℝ)
    let N := fun (_ : Fin 1) (_ : Unit) => (0 : ℝ)
    tail (fun _ => 1) M 0 - tail (fun _ => 1) M 1 =
      tail (fun _ => 1) N 0 - tail (fun _ => 1) N 1 := by
  intro M N
  refine ((plateauCriterion M law).2.1 (by simp) N N (1 / 2) (1 / 2) 0 1
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_).2
  all_goals norm_num [tail, M, N, score]

end Cslib.Bioinformatics.Motifs.PWM.PlateauTest
