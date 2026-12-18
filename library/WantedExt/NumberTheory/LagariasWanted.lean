/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lagarias criterion is equivalent to RH

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.NumberTheory.Lagarias` — riemann_hypothesis_iff_lagarias_elementary_criterion (manifest `manifests/problems/riemann_hypothesis_iff_lagarias_elementary_criterion.toml`, rev 1, submitter Kim Morrison, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.NumberTheory.LagariasWanted` namespace. Mathematical
statements are unchanged. Source: https://arxiv.org/abs/math/0008177
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

namespace MathlibExt.NumberTheory.LagariasWanted
namespace NumberTheory

open scoped ArithmeticFunction.sigma

/-!
Lagarias' elementary criterion for the Riemann hypothesis.

Mathlib already provides `RiemannHypothesis`, harmonic numbers `harmonic`, and the divisor-sum
function `σ`, so the equivalence can be stated directly.
-/

def LagariasElementaryCriterion : Prop :=
  ∀ n : ℕ,
    0 < n →
      ((σ 1 n : ℕ) : ℝ) ≤
        (harmonic n : ℝ) +
          Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ)

/-- **Lagarias' elementary criterion for the Riemann hypothesis.** The Riemann hypothesis holds
(every zero $s$ of the Riemann zeta function with $s \ne 1$ that is not one of the trivial zeros
$-2, -4, -6, \dots$ has real part $1/2$) if and only if, for every positive integer $n$,
$$\sigma(n) \le H_n + e^{H_n} \log H_n,$$
where $\sigma(n)$ is the sum of the positive divisors of $n$ and $H_n = \sum_{k=1}^{n} 1/k$ is
the $n$-th harmonic number.

As of 7 December 2026, this equivalence is not proved here. Its left side, Mathlib's
`RiemannHypothesis`, has a Lean proof outside this library (the theorem `riemannHypothesis` of
Levent Alpöge's Lean library of 20 November 2026, mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026), with Lean 4.33.1 and Mathlib
commit 0df444a360eaa60ab8c11dca51a86af692955474; its source archive `lean.tar.gz` has sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, as A. Sutherland's verification
record (https://math.mit.edu/~drew/grh/, last updated 27 November 2026) gives it; its statement is
certified in the joint statement of the Lean FRO and the Mathlib Initiative of 21 November 2026,
`posts/riemann_hypothesis.md` of https://github.com/leanprover-community/blog at commit
d01066fd27759b7abae93e1b137090f3b5996a0f, where `comparator` and `con-leche --compare` both confirm
"that the theorem proved in Alpöge’s library is exactly Mathlib’s statement of the Riemann
Hypothesis"; these checks are reported by those sources and were not run here). Lagarias (2002,
Theorem 1.1) states: "Problem $E$ is equivalent to the Riemann hypothesis." Problem E reads: "Let
$H_{n}=\sum\limits_{j=1}^{n}\frac{1}{j}$. Show that, for each $n\geq 1$,
$\sum_{d|n}d\leq H_{n}+\exp(H_{n})\log(H_{n}),$ with equality only for $n=1$."

Source: https://arxiv.org/abs/math/0008177 Via leanprover/lean-eval@38361be, problem
`riemann_hypothesis_iff_lagarias_elementary_criterion`; J. C. Lagarias, An elementary problem
equivalent to the Riemann hypothesis, Amer. Math. Monthly 109 (2002), no. 6, 534–543,
https://doi.org/10.1080/00029890.2002.11919883, quoted as rendered in arXiv:math/0008177v2 (ar5iv,
https://ar5iv.labs.arxiv.org/html/math/0008177), §1, Problem E and Theorem 1.1; L. Alpöge, Lean
library of 20 November 2026, `src/Main.lean`, theorem `riemannHypothesis`, as mirrored on branch
`original` of https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH Lean
proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November 2026),
Source archive row; Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis,
joint statement, 21 November 2026 (byline as revised on 23 November 2026),
https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
-/
public theorem_wanted riemann_hypothesis_iff_lagarias_elementary_criterion :
    RiemannHypothesis ↔ LagariasElementaryCriterion

end NumberTheory

end MathlibExt.NumberTheory.LagariasWanted
