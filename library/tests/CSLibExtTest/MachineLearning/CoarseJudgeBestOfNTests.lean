/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.CoarseJudgeBestOfN
import Mathlib.Tactic.NormNum

/-!
# Tests for best-of-n with a judge of K levels

* With $K = 10$, the number $1 - 1/(2K) - \frac1K \sum_{b=1}^{K-1} (b/K)^n$ is at most $19/20$ for
  every natural $n$.
* With $K = 2$ levels and $n = 2$ answers, the chosen answer has mean quality $5/8$.
* The best of $19$ independent uniform draws on $[0, 1]$ has mean $19/20$.

The first example has no hypothesis. The second assumes, on a probability space, measurable
independent uniform levels, integrable offsets of mean $1/2$, and a measurable choice of an answer
of the largest level, independent of each offset; the third assumes measurable independent draws
with the uniform law on $[0, 1]$. Every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.CoarseJudge

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.CoarseJudge

/-- With $K = 10$, the number $1 - 1/(2K) - \frac1K \sum_{b=1}^{K-1} (b/K)^n$ is at most $19/20$ for
every natural $n$. -/
example (n : ℕ) :
    1 - 1 / (2 * ((10 : ℕ) : ℝ)) - (∑ b ∈ Ico 1 (10 : ℕ), ((b : ℝ) / (10 : ℕ)) ^ n) / (10 : ℕ) ≤
      19 / 20 := by
  have h := (coarse_le_perfect n (K := 10) (by norm_num)).1
  refine h.trans (le_of_eq ?_)
  norm_num

/-- With $K = 2$ levels and $n = 2$ answers, the chosen answer has mean quality $5/8$. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Fin 2 → Ω → Fin 2} {V : Fin 2 → Ω → ℝ} {C : Ω → Fin 2} (hJ : ∀ i, Measurable (J i))
    (hind : iIndepFun J P) (hlaw : ∀ i b, P.real (J i ⁻¹' {b}) = 1 / 2)
    (hV : ∀ i, Integrable (V i) P) (hVmean : ∀ i, ∫ ω, V i ω ∂P = 1 / 2) (hC : Measurable C)
    (hCmax : ∀ ω i, J i ω ≤ J (C ω) ω) (hCV : ∀ i, IndepFun C (V i) P) :
    ∫ ω, ((J (C ω) ω : ℕ) + V (C ω) ω) / 2 ∂P = 5 / 8 := by
  have h := integral_chosen_quality hJ hind (by simpa using hlaw) hV hVmean hC hCmax hCV
  norm_num at h
  exact h

/-- The best of $19$ independent uniform draws on $[0, 1]$ has mean $19/20$. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin 19 → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = volume.restrict (Set.Icc 0 1)) :
    ∫ ω, ⨆ i, X i ω ∂P = 19 / 20 := by
  rw [integral_iSup_uniform (by norm_num) hX hind hlaw]
  norm_num

end CSLibExtTest.MachineLearning.CoarseJudge
