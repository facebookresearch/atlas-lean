/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.RewardStackCanonicalLaw
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Functions of the history in the reward-stack and canonical bandit models

The history `(A_1, X_1, …, A_n, X_n)` of the reward-stack model `rewardStackLaw ν π n` has the
canonical law `canonicalLaw ν π n` (`map_snd_rewardStackLaw`). So every measurable function of the
history has the same law in the two models, the push-forward of that law under the function; in
particular, the pull count `pullCount i` of every arm `i` does (Lattimore and Szepesvári,
Section 4.6).

## Main statements

* `map_rewardStackLaw_eq_map_canonicalLaw`: every measurable function of the history, and in
  particular every arm's pull count, has the same law in the reward-stack model as under the
  canonical law, as push-forwards of probability measures (`ProbabilityMeasure.map`);
  `map_rewardStackLaw_comp_snd` is the same equality of image measures (`Measure.map`).

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Section 4.6 (the reward-stack model and Proposition 4.8) and Exercise 4.4.
-/

@[expose] public section

open MeasureTheory

namespace Cslib.MachineLearning.Bandit

universe u

variable {k : ℕ} (ν : StochasticBandit k) (π : Policy k)

/- The image of the reward-stack law under a measurable function of the history is the image of the
canonical law under that function. -/
theorem map_rewardStackLaw_comp_snd {β : Type*} [MeasurableSpace β] {n : ℕ}
    {f : History k n → β} (hf : Measurable f) :
    (rewardStackLaw ν π n).map (fun p ↦ f p.2) = (canonicalLaw ν π n).map f := by
  have h : (fun p : (ℕ → Fin k → ℝ) × History k n ↦ f p.2) = f ∘ Prod.snd := rfl
  rw [h, ← Measure.map_map hf measurable_snd, map_snd_rewardStackLaw]

/-- **Functions of the history in the reward-stack and canonical bandit models.** Let
`ν = (P_1, …, P_k)` be a stochastic bandit with `k` arms and reward distributions on `ℝ`, let `π`
be a policy, given by probability kernels from the histories of the earlier rounds to the arms,
and fix a horizon `n ≥ 0`. Every measurable function of the history `(A_1, X_1, …, A_n, X_n)` has
the same law in the reward-stack model of `ν` and `π` (`rewardStackLaw`) as under the canonical
law `ℙ_{νπ}` (`canonicalLaw`). In particular, for every arm `i`, the pull count `T_i(n)`
(`pullCount`), the number of rounds `t ≤ n` with `A_t = i`, has the same law in the two models.

In Lean, the law of a function `f` of the history is the push-forward of a probability measure
(`ProbabilityMeasure.map`): under the reward-stack model, a probability measure on the pairs `p`
of the stacks and the history, it is the push-forward under `p ↦ f p.2`, and under the canonical
law it is the push-forward under `f`. The function takes values in any measurable space `β`. Arms
are counted from `0`: the source's arm `i` is the arm `i - 1` of `Fin k`. -/
theorem map_rewardStackLaw_eq_map_canonicalLaw (n : ℕ) :
    (∀ (β : Type u) [MeasurableSpace β] (f : History k n → β), Measurable f →
      ProbabilityMeasure.map (Ω := (ℕ → Fin k → ℝ) × History k n)
          ⟨rewardStackLaw ν π n, inferInstance⟩ (fun p ↦ f p.2) =
        ProbabilityMeasure.map (Ω := History k n) ⟨canonicalLaw ν π n, inferInstance⟩ f) ∧
    ∀ i : Fin k,
      ProbabilityMeasure.map (Ω := (ℕ → Fin k → ℝ) × History k n)
          ⟨rewardStackLaw ν π n, inferInstance⟩ (fun p ↦ pullCount i p.2) =
        ProbabilityMeasure.map (Ω := History k n) ⟨canonicalLaw ν π n, inferInstance⟩
          (pullCount i) :=
  ⟨fun _ _ _ hf ↦ Subtype.ext (map_rewardStackLaw_comp_snd ν π hf),
    fun i ↦ Subtype.ext (map_rewardStackLaw_comp_snd ν π (measurable_pullCount i))⟩

end Cslib.MachineLearning.Bandit
