/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.Strips.BinaryCounter

/-!
# Tests for the binary counter as a STRIPS task

The examples check that on $3$ bits the plan of the operators $0, 1, 0, 2, 0, 1, 0$ is valid and
that no valid plan has $6$ operators, and that on $0$ bits the empty plan is valid. The
lower bound is stated for every valid plan; the other examples have no hypothesis.
-/

namespace Cslib.Planning.Strips.BinaryCounter

open Finset

/-- On $3$ bits, the plan of the operators $0, 1, 0, 2, 0, 1, 0$ is valid. -/
example : (counterTask 3).ValidPlan
    ([0, 1, 0, 2, 0, 1, 0].map (counterOp 3)) := by
  simp only [List.map_cons, List.map_nil]
  refine ⟨univ, ?_, ⟨subset_refl _, disjoint_empty_left _⟩⟩
  have last : ∀ t : Finset (Fin 3), t = univ → (counterTask 3).ResultExecutes t [] univ :=
    fun t ht => ht ▸ Task.ResultExecutes.nil
  repeat' refine Task.ResultExecutes.cons (List.mem_ofFn.2 ⟨_, rfl⟩) ?_
  exact last _ (by decide)

/-- On $3$ bits, no valid plan has $6$ operators. -/
example (plan : List (Operator (Fin 3))) (h : (counterTask 3).ValidPlan plan) :
    7 ≤ plan.length :=
  (isLeast_length 3).2 ⟨plan, h, rfl⟩

/-- On $0$ bits, the empty plan is valid. -/
example : (counterTask 0).ValidPlan [] :=
  ⟨∅, Task.ResultExecutes.nil, ⟨by simp [counterTask], disjoint_empty_left _⟩⟩

end Cslib.Planning.Strips.BinaryCounter
