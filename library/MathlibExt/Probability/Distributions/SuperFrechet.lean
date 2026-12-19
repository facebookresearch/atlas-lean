/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw

/-!
# Super-Fréchet distributions

The class of probability laws on `ℝ` that are laws of `f(Y)`, for `Y` with the Fréchet
distribution function `exp (-1 / x)` and `f` strictly increasing and convex on `[0, ∞)` with
`f(0) = 0`.

Source: Y. Chen and S. Shneer, "Risk aggregation and stochastic dominance for a class of
heavy-tailed distributions", ASTIN Bulletin (2026), Section 4, Definition 4,
https://doi.org/10.1017/asb.2025.10053.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- **Super-Fréchet distribution.** A law `μ` belongs to this class exactly when it is a
probability law and the law of `f(Y)`, where `Y` has a probability law `ν` with CDF
`exp (-1 / x)` for `x > 0` (and zero for `x ≤ 0`), and `f : [0, ∞) → [0, ∞)` is strictly
increasing, convex, and satisfies `f(0) = 0`. Here `f` is represented by a real-valued
extension, with all its shape and nonnegativity conditions restricted to `[0, ∞)`.
`HasLaw f μ ν` expresses the law of `f(Y)` on the canonical probability space with law `ν`,
including almost everywhere measurability. A random variable is super-Fréchet when its law
belongs to this class.

Source: Y. Chen and S. Shneer, "Risk aggregation and stochastic dominance for a class of
heavy-tailed distributions", ASTIN Bulletin (2026), Section 4, Definition 4,
https://doi.org/10.1017/asb.2025.10053. -/
def superFrechetClass : Set (Measure ℝ) :=
  {μ | IsProbabilityMeasure μ ∧
    ∃ (ν : Measure ℝ) (f : ℝ → ℝ),
      IsProbabilityMeasure ν ∧
      (∀ x : ℝ, 0 < x → cdf ν x = Real.exp (-1 / x)) ∧
      (∀ x : ℝ, x ≤ 0 → cdf ν x = 0) ∧
      StrictMonoOn f (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) f ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) ∧
      f 0 = 0 ∧
      HasLaw f μ ν}

end ProbabilityTheory
