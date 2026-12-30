/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Ergodic.OppositeShift

open MeasureTheory MathlibExt.Dynamics.Ergodic Set

-- Equality on a two-cycle has the whole diagonal, but each row has only half the mass.
example {μ : Measure Bool} [IsProbabilityMeasure μ] (h : Ergodic Bool.not μ)
    (hm : ∀ a, μ.real {a} ≤ 1 / 2) : μ.real (univ : Set Bool) ≤ 2 * (1 / 2) := by
  rw [← show {x : Bool | x = x} = univ by simp]
  refine measureReal_diagonal_le_two_mul (R := Eq) h (fun i : Bool => {i}) (fun i => {i})
    (fun _ => measurableSet_singleton _) (fun _ => measurableSet_singleton _) ?_ ?_ ?_
  · simp
  · intro x y
    cases x <;> cases y <;> decide
  · exact ae_of_all _ fun x => by simpa [eq_comm] using hm x
