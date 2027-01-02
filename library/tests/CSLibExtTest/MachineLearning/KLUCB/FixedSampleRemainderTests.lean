/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.KLUCB.FixedSampleRemainder

/-!
# Tests for the fixed-sample remainder of a suboptimal kl-UCB arm

* The reward stacks of a bandit with rewards in $[0, 1]$: the entries of one arm, of mean $p$,
  against a level $q$ with $0 < p < q < 1$, give the remainder bound for every budget $F > 0$.

The example assumes rewards in $[0, 1]$, a mean $p$ of the arm with $0 < p < q < 1$, and $F > 0$.
-/

namespace CSLibExtTest.MachineLearning.KLUCB.FixedSampleRemainderTests

open MeasureTheory ProbabilityTheory Real Cslib.MachineLearning Cslib.MachineLearning.Bandit
open Cslib.MachineLearning.KLUCB MathlibExt.InformationTheory
open scoped ENNReal unitInterval

/-- The entries of one arm's reward stack, for rewards in $[0, 1]$. -/
example {k : ℕ} (ν : StochasticBandit k) (hν : ∀ c, ∀ᵐ r ∂ν.law c, r ∈ Set.Icc 0 1) (a : Fin k)
    {p q : I} (hmean : ν.mean a = p) (hp : 0 < (p : ℝ)) (hpq : p < q) (hq : (q : ℝ) < 1)
    {F : ℝ} (hF : 0 < F) :
    ∑' j : ℕ, UCB.stackLaw ν {x | (q : ℝ) ≤
        UCB.empMean (fun s ↦ x s a) (⌈F / (binaryRelativeEntropy p q).toReal⌉₊ + 1 + j) ∨
        ((⌈F / (binaryRelativeEntropy p q).toReal⌉₊ + 1 + j : ℕ) : ℝ≥0∞) *
          binaryRelativeEntropy (Set.projIcc 0 1 zero_le_one (UCB.empMean (fun s ↦ x s a)
            (⌈F / (binaryRelativeEntropy p q).toReal⌉₊ + 1 + j))) q ≤ ENNReal.ofReal F} ≤
      ENNReal.ofReal (√(2 * π) * Real.log (q * (1 - p) / (p * (1 - q))) /
          ((binaryRelativeEntropy p q).toReal * √(binaryRelativeEntropy p q).toReal) * √F +
        2 * Real.log (q * (1 - p) / (p * (1 - q))) ^ 2 /
          (binaryRelativeEntropy p q).toReal ^ 2) := by
  have hind : iIndepFun (fun (s : ℕ) (x : ℕ → Fin k → ℝ) ↦ x s a) (UCB.stackLaw ν) := by
    simpa using UCB.iIndepFun_entry_sub ν a 0
  refine tsum_measure_far_le (X := fun s (x : ℕ → Fin k → ℝ) ↦ x s a) hind ?_ ?_ ?_ hp hpq hq hF
    rfl rfl
  · exact fun n ↦ ((measurable_pi_apply a).comp (measurable_pi_apply n)).aemeasurable
  · intro n
    have hm : Measurable fun x : ℕ → Fin k → ℝ ↦ x n a :=
      (measurable_pi_apply a).comp (measurable_pi_apply n)
    have h := hν a
    rw [← map_stack_apply ν n a] at h
    exact ae_of_ae_map hm.aemeasurable h
  · intro n
    rw [UCB.stackLaw, integral_stack_apply, hmean]

end CSLibExtTest.MachineLearning.KLUCB.FixedSampleRemainderTests
