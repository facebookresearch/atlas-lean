/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import MathlibExt.NumberTheory.RobinCriterion.Converse
import MathlibExt.NumberTheory.RobinCriterion.Forward

/-!
# Robin's criterion

The Riemann hypothesis is equivalent to the strict inequality `σ(n) < exp(γ) n log(log n)` for
every natural number `n > 5040`. The forward direction combines a bound for the smoothed
prime-power sum with elementary estimates for small logarithms. In the reverse direction the
inequalities bound a prime-power error whose Mellin transform detects zeros to the right of
the critical line.
-/

namespace MetaMathlibExt

/-- **Robin's criterion for the Riemann hypothesis.** The Riemann hypothesis holds if and only if
$\sigma(n) < e^{\gamma}\, n \log\log n$ for every natural number $n > 5040$, where $\sigma(n)$ is
the sum of the positive divisors of $n$, $\gamma$ is the Euler–Mascheroni constant, and
$\log$ is the natural logarithm.

The left side of the equivalence, Mathlib's
`RiemannHypothesis`, has a Lean proof outside this library (the theorem `riemannHypothesis` of
Levent Alpöge's Lean library of 20 November 2026, mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026), with Lean 4.33.1 and Mathlib
commit 0df444a360eaa60ab8c11dca51a86af692955474; its source archive `lean.tar.gz` has sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, as A. Sutherland's verification
record (https://math.mit.edu/~drew/grh/, last updated 27 November 2026) gives it; its statement is
certified in the joint statement of the Lean FRO and the Mathlib Initiative of 21 November 2026,
`posts/riemann_hypothesis.md` of https://github.com/leanprover-community/blog at commit
d01066fd27759b7abae93e1b137090f3b5996a0f; these checks are reported by those sources and were
not run here).

Source: Sadegh Nazardonyavi and Semyon Yakubovich, "Extremely Abundant
Numbers and the Riemann Hypothesis", Journal of Integer Sequences 17
(2014), Article 14.2.8, abstract, lines 77–80, attributed there to Robin,
<https://cs.uwaterloo.ca/journals/JIS/VOL17/Nazar/nazar4.tex>; L. Alpöge, Lean library of 20
November 2026, `src/Main.lean`, theorem `riemannHypothesis`, as mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH Lean
proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November 2026),
Source archive row; Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis,
joint statement, 21 November 2026 (byline as revised on 23 November 2026),
https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
-/
public theorem robin_criterion_for_riemann_hypothesis :
    RiemannHypothesis ↔
      ∀ n : ℕ, 5040 < n →
        (ArithmeticFunction.sigma 1 n : ℝ) <
          Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) :=
  ⟨Robin.robin_of_rh, Robin.rh_of_robin⟩

end MetaMathlibExt
