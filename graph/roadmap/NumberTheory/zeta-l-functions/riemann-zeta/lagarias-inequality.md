# Lagarias' inequality for every positive integer

The statement that for every positive integer $n$,

$$
\sigma(n) \le H_n + e^{H_n} \log H_n,
$$

where $\sigma(n)$ is the sum of the positive divisors of $n$ and $H_n = \sum_{k=1}^{n} 1/k$ is the
$n$-th harmonic number.

This is the Riemann hypothesis read through Lagarias' elementary criterion, which states that the
Riemann hypothesis holds if and only if the inequality holds for every positive integer $n$.

## Remarks

**The source's claims beyond the statement above.** Lagarias (*Amer. Math. Monthly* 109 (2002), 534–543; arXiv:math/0008177v2, §1) states as his Problem E that $\sigma(n) \le H_n + \exp(H_n) \log(H_n)$ for each $n \ge 1$, "with equality only for n = 1", and proves that "Problem E is equivalent to the Riemann hypothesis" (Theorem 1.1).

Bombieri (2006, p. 108) writes: "In the opinion of many mathematicians, the Riemann hypothesis, and its extension to general classes of L-functions, is probably the most important open problem in pure mathematics today." In a joint statement of 21 November 2026, the Lean FRO and the Mathlib Initiative write: "We hereby certify that both the statement and the proof of the Riemann Hypothesis are correct." They write that "the theorem proved in Alpöge’s library is exactly Mathlib’s statement of the Riemann Hypothesis."

## Proof depends on

- [Riemann hypothesis](zeros-of-the-riemann-zeta-function/riemann-hypothesis.md)
- [Lagarias' elementary criterion for the Riemann hypothesis](riemann-hypothesis-iff-lagarias-elementa.md)

## Sources

- J. C. Lagarias, *An elementary problem equivalent to the Riemann hypothesis*, Amer. Math. Monthly 109 (2002), 534–543, arXiv:math/0008177, for the criterion.
- E. Bombieri, The Riemann Hypothesis, in The Millennium Prize Problems (J. Carlson, A. Jaffe and A. Wiles, eds.), Clay Mathematics Institute and American Mathematical Society, 2006, §1, p. 108, quoted from the Clay Mathematics Institute's PDF of the book, https://www.claymath.org/library/monographs/MPPc.pdf.
- Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis, joint statement, 21 November 2026 (byline as revised on 23 November 2026), https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
