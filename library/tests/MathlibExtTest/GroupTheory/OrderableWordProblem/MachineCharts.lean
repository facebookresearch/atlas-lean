/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.OrderableWordProblem.MachineCharts

namespace MathlibExt.GroupTheory.OrderableWordProblem

example : address 0 = 0 := by decide

example : address 2 = 7 := by decide

example : ∃ s : ChartSystem, ∃ n, s.mark s.start (Pi.single s.input (address n : ℤ)) = true := by
  obtain ⟨s⟩ := exists_chartSystem
  refine ⟨s, ?_⟩
  by_contra! h
  apply s.hard
  simp [h]
  exact ⟨fun _ => isTrue trivial, Computable.const true⟩

end MathlibExt.GroupTheory.OrderableWordProblem
