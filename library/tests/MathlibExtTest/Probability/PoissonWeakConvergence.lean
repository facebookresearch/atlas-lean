/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PoissonWeakConvergence

/-!
# Tests: Poisson convergence in law

Signature restatements of the theorems in
`MathlibExt.Probability.PoissonWeakConvergence`, a concrete evaluation of the
approximating success probability at `λ = 2, n = 2`, concrete Poisson point
probabilities and their negative logarithms, and `#print axioms` checks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal unitInterval
open MathlibExt.Probability.PoissonWeakConvergence

namespace MathlibExtTest.Probability.PoissonWeakConvergence

/-- Signature restatement: characteristic function of a binomial law. -/
theorem charFun_binomialProbMeasure_test (n : ℕ) (p : I) (t : ℝ) :
    charFun (binomialProbMeasure n p : Measure ℝ) t =
      ((1 - (p : ℝ)) + (p : ℝ) * Complex.exp (↑t * Complex.I)) ^ n :=
  charFun_binomialProbMeasure n p t

/-- Signature restatement: characteristic function of a Poisson law. -/
theorem charFun_poissonProbMeasure_test (lam : ℝ≥0) (t : ℝ) :
    charFun (poissonProbMeasure lam : Measure ℝ) t =
      Complex.exp (↑lam * (Complex.exp (↑t * Complex.I) - 1)) :=
  charFun_poissonProbMeasure lam t

/-- Signature restatement: `n * (λ / (n + λ)) → λ`. -/
theorem tendsto_mul_poissonApproxProb_test (lam : ℝ≥0) :
    Tendsto (fun n : ℕ => (n : ℝ) * (poissonApproxProb lam n : ℝ)) atTop
      (𝓝 (lam : ℝ)) :=
  tendsto_mul_poissonApproxProb lam

/-- Signature restatement: characteristic functions of the approximating binomial
laws converge pointwise to the Poisson characteristic function. -/
theorem tendsto_charFun_binomialPoissonApprox_test (lam : ℝ≥0) (t : ℝ) :
    Tendsto (fun n => charFun (binomialPoissonApprox lam n : Measure ℝ) t) atTop
      (𝓝 (charFun (poissonProbMeasure lam : Measure ℝ) t)) :=
  tendsto_charFun_binomialPoissonApprox lam t

/-- Signature restatement: Poisson convergence in law. -/
theorem tendsto_binomialPoissonApprox_test (lam : ℝ≥0) :
    Tendsto (fun n => binomialPoissonApprox lam n) atTop
      (𝓝 (poissonProbMeasure lam)) :=
  tendsto_binomialPoissonApprox lam

/-- Concrete evaluation: at `λ = 2, n = 2` the approximating success probability
is `2 / (2 + 2) = 1 / 2`. -/
theorem poissonApproxProb_two_two :
    (poissonApproxProb 2 2 : ℝ) = 1 / 2 := by
  change (2 : ℝ) / ((2 : ℝ) + (2 : ℝ)) = 1 / 2
  norm_num

/-- At `t = 0` every characteristic function in the approximation equals `1`. -/
theorem charFun_binomialPoissonApprox_zero (lam : ℝ≥0) (n : ℕ) :
    charFun (binomialPoissonApprox lam n : Measure ℝ) 0 = 1 := by
  change charFun (binomialProbMeasure n (poissonApproxProb lam n) : Measure ℝ) 0 = 1
  rw [charFun_binomialProbMeasure]
  simp

/-- Signature restatement: the Poisson point probabilities `e^{-λ} λ^r / r!`. -/
theorem poissonProbMeasure_real_singleton_test (lam : ℝ≥0) (r : ℕ) :
    (poissonProbMeasure lam : Measure ℝ).real {(r : ℝ)} =
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ r / r.factorial :=
  poissonProbMeasure_real_singleton lam r

/-- Concrete evaluation: the Poisson law of rate `2` gives `3` the probability
`e^{-2} 2^3 / 3! = e^{-2} · 8 / 6`. -/
theorem poissonProbMeasure_two_real_three :
    (poissonProbMeasure 2 : Measure ℝ).real {((3 : ℕ) : ℝ)} = Real.exp (-2) * 8 / 6 := by
  rw [poissonProbMeasure_real_singleton]
  norm_num [Nat.factorial]

/-- Concrete evaluation: the Poisson law of rate `0` gives `2` probability zero. -/
theorem poissonProbMeasure_zero_real_two :
    (poissonProbMeasure 0 : Measure ℝ).real {((2 : ℕ) : ℝ)} = 0 :=
  poissonProbMeasure_zero_real_singleton (by decide)

/-- Concrete evaluation: the Poisson law of rate `1` gives `0` the probability `e^{-1}`, whose
negative logarithm is `1`. -/
theorem neg_log_poissonProbMeasure_one_real_zero :
    -Real.log ((poissonProbMeasure 1 : Measure ℝ).real {((0 : ℕ) : ℝ)}) = 1 := by
  rw [neg_log_poissonProbMeasure_real_singleton 1 0 (Or.inr rfl)]
  simp

/-- Concrete evaluation: for the Poisson law of rate `2`, the point `1` has
`-log P(1) = 2 - log 2`. -/
theorem neg_log_poissonProbMeasure_two_real_one :
    -Real.log ((poissonProbMeasure 2 : Measure ℝ).real {((1 : ℕ) : ℝ)}) = 2 - Real.log 2 := by
  rw [neg_log_poissonProbMeasure_real_singleton 2 1 (Or.inl (by norm_num))]
  simp

#print axioms tendsto_binomialPoissonApprox
#print axioms charFun_binomialProbMeasure
#print axioms charFun_poissonProbMeasure

end MathlibExtTest.Probability.PoissonWeakConvergence
