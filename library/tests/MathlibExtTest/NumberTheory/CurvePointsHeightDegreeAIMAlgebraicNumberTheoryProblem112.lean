/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CurvePointsHeightDegreeAIMAlgebraicNumberTheoryProblem112

open MathlibExt.NumberTheory.CurvePointsHeightDegreeAIMAlgebraicNumberTheoryProblem112Wanted

example : RatHeightLE ⟨-2, 3, by decide, by decide⟩ 3 := by unfold RatHeightLE; decide

example : ¬ RatHeightLE ⟨-2, 3, by decide, by decide⟩ 2 := by unfold RatHeightLE; decide

example : ¬ RatHeightLE ⟨4, 3, by decide, by decide⟩ 3 := by unfold RatHeightLE; decide

example (P : MvPolynomial (Fin 2) ℚ) : curvePointCount P 0 = 0 := by
  have h (x : Fin 2 → ℚ) : ¬ ∀ i, RatHeightLE (x i) 0 :=
    fun hx => (not_le.mpr (x 0).pos) (hx 0).2
  simp [curvePointCount, h]

example : planeCurvePointsAtHeightDegree := planeCurvePointsAtHeightDegree_holds

#print axioms planeCurvePointsAtHeightDegree_holds
