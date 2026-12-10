# Lagarias' elementary criterion for the Riemann hypothesis

The Riemann hypothesis holds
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

## Sources

- https://arxiv.org/abs/math/0008177. Problem `riemann_hypothesis_iff_lagarias_elementary_criterion` of the lean-eval benchmark.
- L. Alpöge, Lean library of 20 November 2026, `src/Main.lean`, theorem `riemannHypothesis`, as mirrored on branch `original` of https://github.com/leanprover-community/riemann-hypothesis at commit 40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH Lean proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November 2026), Source archive row; Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis, joint statement, 21 November 2026 (byline as revised on 23 November 2026), https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
