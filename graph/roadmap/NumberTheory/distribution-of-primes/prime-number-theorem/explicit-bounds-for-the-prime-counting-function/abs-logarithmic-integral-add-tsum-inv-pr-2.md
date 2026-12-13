# Tails of prime power sums under the Riemann hypothesis

Assume the Riemann
hypothesis. Then for every integer $n \ge 2$ and every real $x \ge 599$,

$$
\Big|\operatorname{li}(x^{1-n}) + \sum_{p > x} \frac{1}{p^n}\Big| <
\frac{1}{8\pi x^{n - 1/2}} \Big(1 + \frac{2n}{2n-1}\Big) \Big(\log x + \frac{2}{2n-1}\Big),
$$

where $\operatorname{li}$ is the logarithmic integral and the sum runs over the primes $p > x$.

As of 7 December 2026, this statement is not proved here. Its conclusion follows from Mathlib's
`RiemannHypothesis`, which has a Lean proof outside this library (the theorem `riemannHypothesis` of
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
Hypothesis"; these checks are reported by those sources and were not run here), by Proposition 9 of
the cited source (INTEGERS 24 (2024), Article A34), whose hypothesis reads "Under the assumption
that the Riemann hypothesis is true". Its inequality, as rendered in arXiv:2203.05917v4, Proposition
6.5 (the same proposition under the arXiv numbering; `\emph{li}` typeset as `\operatorname{li}`),
reads, for a positive integer $n\geq 2$:

$$
\left|\operatorname{li}(x^{1-n})+\sum_{p>x}\frac{1}{p^{n}}\right|\lt \frac{1}{8\pi x^{n-1/2}}
\left(1+\frac{2n}{2n-1}\right)\left(\log x+\frac{2}{2n-1}\right)
$$

for every $x\geq 599$.

## Sources

- Christian Axler, *Effective Estimates for Some Functions Defined over Primes*, INTEGERS 24 (2024), Article A34, Proposition 9.
- L. Alpöge, Lean library of 20 November 2026, `src/Main.lean`, theorem `riemannHypothesis`, as mirrored on branch `original` of https://github.com/leanprover-community/riemann-hypothesis at commit 40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH Lean proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November 2026), Source archive row; Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis, joint statement, 21 November 2026 (byline as revised on 23 November 2026), https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
