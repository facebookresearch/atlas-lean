/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.NonperiodicIndependentSize

/-! # Boundary cases for the primed size of independent systems -/

namespace Cslib.AutomatedReasoning.ConstantFreeWordEquations

example : nonperiodicIndependentSize Bool 0 = none := by
  simp [nonperiodicIndependentSize_def]

example : nonperiodicIndependentSize Bool 1 = none := by
  simp [nonperiodicIndependentSize_def]

example : nonperiodicIndependentSize Empty 2 = none := by
  simp [nonperiodicIndependentSize_def, not_nontrivial_iff_subsingleton]
  infer_instance

example : nonperiodicIndependentSize Unit 3 = none := by
  simp [nonperiodicIndependentSize_def, not_nontrivial_iff_subsingleton]
  infer_instance

-- At the threshold the family is nonempty. The flag must select the restricted size.
example : nonperiodicIndependentSize Bool 2 = some (independentSize Bool (Fin 2) true) := by
  simp [nonperiodicIndependentSize_def, (inferInstance : Nontrivial Bool)]

-- Periodicity is tested even on variables not mentioned by an equation.
example : HasNonperiodicSolution Bool (∅ : System (Fin 2)) := by
  refine ⟨fun i => [decide (i = 0)], by simp [Solves], ?_⟩
  rintro ⟨w, hw⟩
  obtain ⟨m, hm⟩ := hw 0
  obtain ⟨n, hn⟩ := hw 1
  change [true] = _ at hm
  change [false] = _ at hn
  have h : [true] ++ [false] = [false] ++ [true] := by
    rw [hm, hn, ← List.flatten_append, ← List.flatten_append, ← List.replicate_add,
      ← List.replicate_add, Nat.add_comm]
  contradiction

end Cslib.AutomatedReasoning.ConstantFreeWordEquations
