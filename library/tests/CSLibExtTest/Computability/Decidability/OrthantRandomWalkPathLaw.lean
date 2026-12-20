/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.OrthantRandomWalkPathLaw

/-!
# Tests for path laws of a constrained homogeneous random walk

In dimension zero the orthant has one point, so there is one trajectory, and the point mass at it
is a path law of the walk there. The zero measure is a path law of no walk, since a path law is a
probability measure.
-/

namespace CSLibExtTest.Computability.Decidability.OrthantRandomWalkPathLaw

open MeasureTheory ProbabilityTheory ConstrainedHomogeneousRandomWalkWanted

-- The walk in dimension zero: its one face takes its one increment with probability one.
private def zeroWalk : Cslib.Decidability.OrthantRandomWalk 0 where
  p _ _ := 1
  nonneg _ _ := zero_le_one
  sum_eq_one _ := by simp
  zero_of_boundary _ _ h := absurd h (by simp)

-- Two probability measures on the one-point state space of dimension zero are equal.
private theorem eq_of_isProbabilityMeasure (μ ν : Measure (State 0)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : μ = ν := by
  ext s _
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [hs.eq_univ, measure_univ, measure_univ]

/-- In dimension zero, the point mass at the only trajectory is a path law. -/
example : (orthantRandomWalk_pathLaw_wanted zeroWalk).1
    (Measure.dirac (fun _ => fun i => i.elim0)) :=
  ((orthantRandomWalk_pathLaw_wanted zeroWalk).2 _).2
    ⟨inferInstance, fun _ => Filter.Eventually.of_forall fun _ => eq_of_isProbabilityMeasure _ _⟩

/-- The zero measure is a path law of no walk. -/
example {d : ℕ} (W : Cslib.Decidability.OrthantRandomWalk d) :
    ¬ (orthantRandomWalk_pathLaw_wanted W).1 0 := by
  rw [(orthantRandomWalk_pathLaw_wanted W).2]
  rintro ⟨h, -⟩
  exact zero_ne_one (h.measure_univ.symm.trans (by simp)).symm

end CSLibExtTest.Computability.Decidability.OrthantRandomWalkPathLaw
