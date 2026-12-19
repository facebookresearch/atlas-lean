# Pointwise entropy bounds for perfect matchings

In a finite loopless multigraph on $2m$ vertices, with $m\ge 1$ and at least one perfect matching, prescribe any feasible vector $x$ of edge marginals. The largest entropy $H(x)$ of a matching law with those marginals lies between $F(x)-(2-2/m)F(1-x)$ and $F(x)$, where $F$ is the sum of the coordinate terms $-z\log z$ (natural logarithms, with zero contribution at zero). The comparison holds at boundary points and keeps parallel edges as distinct labels.

## Idea

For the upper bound, multiplying the selected marginal weights gives reference weights on matchings. Their total mass is at most one, and they are positive wherever the given law is positive. The lower bound uses a different argument: at a maximum of a slightly relaxed deficit, a sharp face-codimension bound and a covariance inequality force an edge of marginal one. Removing that edge and its endpoints reduces the size of the problem. The lower bound for two vertices is an equality, since choosing a matching amounts to choosing one edge label.

## Statements

- [Pointwise entropy bounds for perfect matchings](pointwise-entropy.md)
- [Refined pointwise lower bound for perfect-matching entropy](lower-bound.md)
- [Pointwise upper bound for perfect-matching entropy](upper-bound.md)
- [Support of perfect-matching product weights](product-support.md)
- [Total mass of perfect-matching product weights](product-mass.md)
- [Sharp active-face codimension bound for perfect matchings](active-face-codimension.md)
- [Matching covariance rank controls the active face directions](covariance-rank-face.md)
- [Weighted second variation at a matching-entropy deficit maximizer](weighted-second-variation.md)
- [A weighted trace bound on positive semidefinite matrix rank](weighted-trace-rank.md)

## Sources

- OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope*, [Theorem 1.1 and Sections 2–3](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf) (unrefereed manuscript).
- The independent [cert-machine report, row `MatchingEntropyBounds`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json), records that on 10 October 2026 Lean and Nanoda accepted [the two-sided statement `OAI.MatchingEntropyBounds.Refined.pointwise_entropy`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/MatchingEntropy/Pointwise.lean#L18-L24) at `fd4aeeb2`, with only `propext`, `Quot.sound`, and `Classical.choice` allowed. The proof modules and their Mathlib pin are unchanged at `3344da59`. The report checks the two-sided theorem, not each supporting page as a separate target.
