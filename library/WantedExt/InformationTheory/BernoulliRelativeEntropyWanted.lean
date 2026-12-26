/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.EReal.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import MathlibExt.InformationTheory.BinaryRelativeEntropyBinaryRelativeEntropySpec

@[expose] public section

open scoped ENNReal MeasureTheory

namespace InformationTheory

/-- Relative entropy between Bernoulli laws on the reals equals binary relative entropy.
For `p, q ∈ [0, 1]`, let `B(p) = (1 - p) δ₀ + p δ₁` be the Bernoulli law on `ℝ`
with its Borel σ-algebra. Then `D(B(p) ‖ B(q)) = d(p, q)` in `(-∞, ∞]`, so
`d(p, q) ≥ 0`; the divergence is infinite exactly when `q ∈ {0, 1}` and `p ≠ q`,
that is, when `B(p)` is not absolutely continuous with respect to `B(q)`.

Sources: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University
Press, 2020, Section 14.2, Theorem 14.1, (14.4) and the formula for
`D(B(p), B(q))` identified with `d(p, q)` of Definition 10.1
(https://tor-lattimore.com/downloads/book/book.pdf); Y. Polyanskiy and Y. Wu,
*Information Theory: From Coding to Learning*, Cambridge University Press, 2025
(prepublication version of 16 August 2024), Example 2.1, equation (2.6). -/
theorem_wanted klDiv_bernoulliReal_eq_binaryRelativeEntropy (p q : unitInterval) :
    ((klDiv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) p)
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) q) : EReal) =
      binaryRelativeEntropy p q) ∧
    (0 ≤ binaryRelativeEntropy p q) ∧
    (klDiv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) p)
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) q) = ∞ ↔
      ((q = 0 ∨ q = 1) ∧ p ≠ q)) ∧
    (((q = 0 ∨ q = 1) ∧ p ≠ q) ↔
      ¬ (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) p) ≪
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) q))

end InformationTheory
