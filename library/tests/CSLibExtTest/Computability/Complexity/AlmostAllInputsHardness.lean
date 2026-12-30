/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.AlmostAllInputsHardness

/-!
# Tests for hardness on almost all inputs for probabilistic time

The function with empty outputs is not hard on almost all inputs for the time bound $n^2$: a
machine that halts at its first step with the empty output runs in time $0 \cdot n^2 + 1$ and
answers correctly on every input and tape.
-/

namespace CSLibExtTest.Computability.Complexity.AlmostAllInputsHardness

open Turing Cslib.Turing Cslib.Turing.RandomTapeTM Cslib.Complexity.Classes MeasureTheory
open scoped ENNReal

/-- The machine that halts at its first step and writes nothing. -/
private def haltAtOnce : RandomTapeTM 0 1 where
  start := 0
  transition _ _ _ := ⟨0, fun _ ↦ (none, 0), none, none⟩
  readOnly _ _ _ := rfl

private theorem haltAtOnce_time : haltAtOnce.RunsInTime (fun _ ↦ 1) := by
  intro x r
  rw [run_eq_iterate]; rfl

private theorem haltAtOnce_output (x : List Bool) (r : ℤ → Bool) :
    (haltAtOnce.run x r 1).output = [] := by
  rw [run_eq_iterate]
  simp [haltAtOnce, Cslib.Turing.MultiTapeTM.stepWith, loadTape]

/-- For the time bound $n^2$, the function with empty outputs is not hard on almost all inputs. -/
example : ¬ IsHardOnAlmostAllInputs (fun _ ↦ 0) (fun n ↦ n ^ 2) (fun _ i ↦ i.elim0) := by
  intro h
  have htime : haltAtOnce.RunsInTime (fun n ↦ 0 * n ^ 2 + 1) := by
    simpa using haltAtOnce_time
  obtain ⟨n₀, hn₀⟩ := h 0 1 0 1 haltAtOnce htime
  have hlt := hn₀ (List.replicate n₀ false) (by simp)
  have huniv : {r : ℤ → Bool | (haltAtOnce.run (List.replicate n₀ false) r
      (0 * (List.replicate n₀ false).length ^ 2 + 1)).output =
        List.ofFn (fun i : Fin 0 ↦ i.elim0)} = Set.univ := by
    ext r
    simp [haltAtOnce_output]
  simp only [huniv, measure_univ] at hlt
  have h23 : (2 / 3 : ℝ≥0∞) ≤ 1 := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num
  exact absurd hlt (not_lt.mpr h23)

end CSLibExtTest.Computability.Complexity.AlmostAllInputsHardness
