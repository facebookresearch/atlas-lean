/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.TopArmsUniformSampling
import Mathlib.Tactic.NormNum

/-!
# Tests for uniform sampling of the best arms

* With no arm to find ($m = 0$), the choice is never wrong.
* With $K = 10$ arms, the $m = 3$ best ahead by $\Delta = 1$ and $n = 64$ pulls of each arm, the
  choice is wrong with probability at most $21 e^{-16}$.

Both examples assume independent rewards, 1-subgaussian around their means, and a choice of $m$
arms with the largest empirical sums; every other hypothesis is proved.
-/

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit.TopArmsUniformSampling

namespace CSLibExtTest.MachineLearning.Bandit.TopArmsUniformSampling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

-- No arm to find.
example {K n : ℕ} {X : Fin K → Fin n → Ω → ℝ} {μ : Fin K → ℝ}
    (hind : iIndepFun (fun p : Fin K × Fin n => X p.1 p.2) P)
    (hsub : ∀ a j, HasSubgaussianMGF (fun ω => X a j ω - μ a) 1 P) (Ŝ : Ω → Finset (Fin K))
    (hŜ : ∀ ω, (Ŝ ω).card = 0 ∧ ∀ a ∈ Ŝ ω, ∀ b ∉ Ŝ ω, ∑ j, X b j ω ≤ ∑ j, X a j ω) :
    P.real {ω | Ŝ ω ≠ ∅} ≤ 0 := by
  have h := measure_ne_le hind hsub (T := ∅) rfl one_pos (by simp) Ŝ hŜ
  simpa using h

-- Ten arms, three best ahead by 1, 64 pulls of each arm.
example {X : Fin 10 → Fin 64 → Ω → ℝ} {μ : Fin 10 → ℝ}
    (hind : iIndepFun (fun p : Fin 10 × Fin 64 => X p.1 p.2) P)
    (hsub : ∀ a j, HasSubgaussianMGF (fun ω => X a j ω - μ a) 1 P) {T : Finset (Fin 10)}
    (hT : T.card = 3) (hgap : ∀ a ∈ T, ∀ b ∉ T, 1 ≤ μ a - μ b) (Ŝ : Ω → Finset (Fin 10))
    (hŜ : ∀ ω, (Ŝ ω).card = 3 ∧ ∀ a ∈ Ŝ ω, ∀ b ∉ Ŝ ω, ∑ j, X b j ω ≤ ∑ j, X a j ω) :
    P.real {ω | Ŝ ω ≠ T} ≤ 21 * Real.exp (-16) := by
  have h := measure_ne_le hind hsub hT one_pos hgap Ŝ hŜ
  norm_num at h
  exact h

end CSLibExtTest.MachineLearning.Bandit.TopArmsUniformSampling
