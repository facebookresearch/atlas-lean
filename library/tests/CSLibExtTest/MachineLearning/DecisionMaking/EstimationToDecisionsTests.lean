/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.DecisionMaking.EstimationToDecisions

/-!
# Tests for the estimation-to-decisions meta-algorithm

The examples hold in decision making with structured observations:

* the Hellinger estimation error of a run is nonnegative; this example assumes nothing;
* an oracle with an estimation bound keeps it at a larger bound and a larger confidence
  parameter; this example assumes the first promise and the two inequalities;
* the oracle that estimates the model generating the data has estimation error $0$, so a learner
  following estimation to decisions has instantaneous regret at most the coefficient relative to
  that model plus the slack; this example assumes that model in the class with bounded means,
  countable decisions or a countably generated space of rewards and observations, and that
  oracle.
-/

namespace Cslib.MachineLearning.DecisionMaking.EstimationToDecisionsTest

open MeasureTheory MathlibExt.Probability.HellingerDistance Cslib.MachineLearning.DecisionMaking

variable {D O : Type} [MeasurableSpace D] [MeasurableSpace O]

/-- The Hellinger estimation error of a run is nonnegative. -/
example (Mstar : Model D O) (p : Learner D O) (oracle : EstimationOracle D O) (T : ℕ)
    (h : History D O T) : 0 ≤ estimationError Mstar p oracle T h := by
  refine Finset.sum_nonneg fun t _ ↦ integral_nonneg fun π ↦ ?_
  have := hellingerDist_nonneg (Mstar.kernel π)
    ((oracle.estimate t fun i ↦ h (Fin.castLE t.isLt.le i)).kernel π)
  positivity

/-- An oracle with an estimation bound keeps it at a larger bound and a larger confidence
parameter. The example assumes the first promise and the two inequalities. -/
example (𝓜 : Set (Model D O)) (oracle : EstimationOracle D O) (T : ℕ) {δ δ' B B' : ℝ}
    (hb : HasEstimationBound 𝓜 oracle T δ B) (hδ : δ ≤ δ') (hB : B ≤ B') :
    HasEstimationBound 𝓜 oracle T δ' B' := by
  intro Mstar hMstar p
  exact (measure_mono fun h hh ↦ hB.trans_lt hh).trans
    ((hb Mstar hMstar p).trans (ENNReal.ofReal_le_ofReal hδ))

/-- The oracle that estimates the model generating the data has estimation error $0$, so a
learner following estimation to decisions has instantaneous regret at most the coefficient
relative to that model plus the slack. The example assumes that model in the class with bounded
means, countable decisions or a countably generated space of rewards and observations, and that
oracle. -/
example [MeasurableSpace.CountableOrCountablyGenerated D (ℝ × O)] {γ η : ℝ}
    {𝓜 : Set (Model D O)} {Mstar : Model D O} (hMstar : Mstar ∈ 𝓜)
    (hbdd : Mstar.HasBoundedMeans) {p : Learner D O}
    (hp : IsE2DLearner γ 𝓜 ⟨fun _ _ ↦ Mstar⟩ η p) (t : ℕ) (h : History D O t) :
    ∫ π, ((⨆ π', Mstar.meanReward π') - Mstar.meanReward π) ∂(p.kernel t h) ≤
      decRef γ 𝓜 Mstar + η := by
  have hzero : ∫ π, 2 * hellingerDist (Mstar.kernel π) (Mstar.kernel π) ^ 2
      ∂(p.kernel t h) = 0 := by
    simp [hellingerDist_self]
  have h1 := hp.integral_le hMstar hbdd t h
  simp only [hzero, mul_zero, add_zero] at h1
  exact h1

end Cslib.MachineLearning.DecisionMaking.EstimationToDecisionsTest
