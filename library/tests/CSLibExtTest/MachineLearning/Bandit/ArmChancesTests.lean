/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.ArmChances

/-!
# Tests for the chances of the arms, round by round

* In round $1$ ($t = 0$) the laws of the first $t$ rounds are the same point mass under any two
  bandits, so that the chances of a set of arms under one bandit and of its complement under the
  other add up to at least $1/2$.
-/

namespace CSLibExtTest.MachineLearning.Bandit.ArmChances

open MeasureTheory ProbabilityTheory InformationTheory Cslib.MachineLearning.Bandit

/-- **In round $1$, the chance of a set of arms under one bandit and the chance of its complement
under another add up to at least $1/2$.** -/
example {k : ℕ} (ν ν' : StochasticBandit k) (π : Policy k) (A : Set (Fin k)) :
    2⁻¹ ≤ ∫⁻ h, π.kernel 0 h A ∂canonicalLaw ν π 0 +
      ∫⁻ h, π.kernel 0 h Aᶜ ∂canonicalLaw ν' π 0 := by
  have h := chance_add_chance_compl_ge ν ν' π 0 A
  rw [canonicalLaw_zero, canonicalLaw_zero, klDiv_self] at h
  simpa using h

end CSLibExtTest.MachineLearning.Bandit.ArmChances
