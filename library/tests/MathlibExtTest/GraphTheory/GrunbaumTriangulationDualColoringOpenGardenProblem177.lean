/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.GrunbaumTriangulationDualColoringOpenGardenProblem177

namespace MathlibExtTest.GraphTheory.GrunbaumTriangulationDualColoringOpenGardenProblem177

open MathlibExt.GraphTheory.GrunbaumTriangulationDualColoringOpenGardenProblem177Wanted

-- The refutation gives a counterexample with at least one dart.
example : ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (α σ : Equiv.Perm D),
    IsSimpleTriangulation α σ ∧ ¬ DualThreeEdgeColorable α σ := by
  classical
  by_contra h
  apply grunbaumConjecture_refuted
  intro D inst α σ htri
  by_cases hD : Nonempty D
  · by_contra hcolor
    exact h ⟨D, inst, hD, α, σ, htri, hcolor⟩
  · exact ⟨fun _ => 0, fun d => (hD ⟨d⟩).elim, fun d => (hD ⟨d⟩).elim⟩

end MathlibExtTest.GraphTheory.GrunbaumTriangulationDualColoringOpenGardenProblem177
