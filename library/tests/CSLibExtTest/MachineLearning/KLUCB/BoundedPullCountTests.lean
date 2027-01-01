/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.KLUCB.BoundedPullCount

/-!
# Tests for the pull-count decomposition of kl-UCB with bounded rewards

* The deterministic instance of kl-UCB with the schedule $f(t) = \log t$, which breaks ties toward
  the least arm, satisfies the decomposition with the cutoff $m = 0$.
* The form of the analysis: an optimal arm $a^*$ whose mean lies in $(0, 1)$, the level $q$ equal
  to that mean, and any policy that follows kl-UCB.

The first example needs only $T \ge K$ rounds; the second one assumes the hypotheses of the
analysis: a nondecreasing schedule, a policy that follows kl-UCB and a mean of $a^*$ in $(0, 1)$.
-/

namespace CSLibExtTest.MachineLearning.KLUCB.BoundedPullCountTests

open MeasureTheory Cslib.MachineLearning Cslib.MachineLearning.Bandit Cslib.MachineLearning.KLUCB
open MathlibExt.InformationTheory
open scoped ENNReal unitInterval

/-- The deterministic instance with $f(t) = \log t$ and the cutoff $m = 0$. -/
example {k : ℕ} [NeZero k] (ν : StochasticBandit k) (a astar : Fin k) (q : I) {T : ℕ}
    (hT : k ≤ T) :
    ∫⁻ h, (pullCount a h : ℝ≥0∞) ∂canonicalLaw ν (boundedKLUCB fun t ↦ Real.log t) T ≤
      1 + (0 : ℕ) + ∑ t ∈ Finset.Ico k T, canonicalLaw ν (boundedKLUCB fun t ↦ Real.log t) t
          {g | boundedKLIndex (fun t ↦ Real.log t) g astar ≤ q} +
        ∑' j : ℕ, UCB.stackLaw ν {x | (q : ℝ) ≤ UCB.empMean (fun s ↦ x s a) (0 + 1 + j) ∨
          ((0 + 1 + j : ℕ) : ℝ≥0∞) * binaryRelativeEntropy
            (Set.projIcc 0 1 zero_le_one (UCB.empMean (fun s ↦ x s a) (0 + 1 + j))) q ≤
              ENNReal.ofReal (Real.log T)} := by
  have hf : Monotone fun t : ℕ ↦ Real.log t := fun s t hst ↦ by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using Real.log_natCast_nonneg t
    · exact Real.log_le_log (by exact_mod_cast hs) (by exact_mod_cast hst)
  exact lintegral_pullCount_boundedKLUCB_le hf (isBoundedKLUCB_boundedKLUCB _) ν a astar q hT 0

/-- The form of the analysis: `q` is the mean of an optimal arm `astar`, in `(0, 1)`. -/
example {k : ℕ} [NeZero k] {f : ℕ → ℝ} (hf : Monotone f) {π : Policy k}
    (hπ : IsBoundedKLUCB f π) (ν : StochasticBandit k) (a astar : Fin k)
    (hq : ν.mean astar ∈ Set.Ioo 0 1) {T : ℕ} (hT : k ≤ T) (m : ℕ) :
    ∫⁻ h, (pullCount a h : ℝ≥0∞) ∂canonicalLaw ν π T ≤
      1 + m + ∑ t ∈ Finset.Ico k T, canonicalLaw ν π t
          {g | boundedKLIndex f g astar ≤ ⟨ν.mean astar, hq.1.le, hq.2.le⟩} +
        ∑' j : ℕ, UCB.stackLaw ν {x | ν.mean astar ≤ UCB.empMean (fun s ↦ x s a) (m + 1 + j) ∨
          ((m + 1 + j : ℕ) : ℝ≥0∞) * binaryRelativeEntropy
            (Set.projIcc 0 1 zero_le_one (UCB.empMean (fun s ↦ x s a) (m + 1 + j)))
              ⟨ν.mean astar, hq.1.le, hq.2.le⟩ ≤ ENNReal.ofReal (f T)} :=
  lintegral_pullCount_boundedKLUCB_le hf hπ ν a astar _ hT m

end CSLibExtTest.MachineLearning.KLUCB.BoundedPullCountTests
