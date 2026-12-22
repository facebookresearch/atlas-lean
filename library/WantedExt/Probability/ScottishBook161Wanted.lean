/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Basic
public import MathlibExt.Probability.SalemZygmundLacunaryCLT

/-!
# Kac’s problem on lacunary sine sums
-/

@[expose] public section

namespace MathlibExt.Probability.ScottishBook161Wanted

/--
**Kac's lacunary central limit theorem.** Let $(r_n)_{n \ge 0}$ be a sequence of positive integers
such that $r_n - (r_0 + r_1 + \dots + r_{n-1})$ tends to $+\infty$ as $n \to \infty$. Then $(r_n)$
satisfies the central limit theorem for lacunary sine sums. The sequence $r_n = 2^n$ satisfies
it as well.

Without a sign restriction the statement is false for integer sequences, so the terms are taken
positive here: the constant sequence $r_n = -1$ satisfies the gap hypothesis, since
$r_n - (r_0 + \dots + r_{n-1}) = n - 1$, but its normalized sum $-\sqrt{n} \sin(2 \pi x)$ is not
asymptotically normal.

The sequence $r_n = 2^n$ does not satisfy the gap hypothesis, since
$2^n - (1 + 2 + \dots + 2^{n-1}) = 1$ for every $n$. The sequence $r_n = 2^{n^2}$ is the example
given in the problem that does satisfy it.

Source: M. Kac, Problem 161 of the Scottish Book; the `2ⁿ` case is affirmative
by R. Salem and A. Zygmund, "On lacunary trigonometric series", Proc. Natl.
Acad. Sci. USA 33 (1947), 333-338, who proved the central limit theorem for
lacunary trigonometric series with ratio bounded away from `1`.
-/
theorem_wanted kacLacunaryCentralLimitTheorem :
    (∀ r : ℕ → ℤ, (∀ k, 0 < r k) →
      Filter.Tendsto (fun n : ℕ => (r n - ∑ k ∈ Finset.range n, r k))
        Filter.atTop Filter.atTop → LacunaryCLT r) ∧
      LacunaryCLT (fun n : ℕ => (2 : ℤ) ^ n)

end MathlibExt.Probability.ScottishBook161Wanted
