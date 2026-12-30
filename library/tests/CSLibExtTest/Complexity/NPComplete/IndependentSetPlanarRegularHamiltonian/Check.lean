/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian.Check

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian

-- The singleton convention for Hamiltonicity cannot admit a degree-four singleton.
example (E : List (ℕ × ℕ)) :
    ¬(WellFormed 4 (1, E, 1) ∧
      TriangleFreeIndependentSet.TriangleFreeIndependentSetFeasible (1, E, 1)) := by
  intro h
  have h₃ : 3 ≤ 1 := ((criteria (by decide : 4 ≤ 4) 1 E 1).mp h).2.1.2.1
  exact (by decide : ¬3 ≤ 1) h₃

end MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian
