# Pointwise entropy bounds for perfect matchings

Let $m\ge 1$ be an integer and let $G$ be a finite loopless multigraph on $2m$ vertices with at least one perfect matching. Let $x$ lie in the convex hull of the perfect-matching indicator vectors, one coordinate per edge label, including distinct coordinates for parallel edges. Write $H(x)$ for the supremum of Shannon entropy over all probability laws on perfect matchings having edge marginals $x$. For $z\in[0,1]^E$, put $F(z)=-\sum_{e\in E}z_e\log z_e$, with natural logarithms and $0\log 0=0$. Then

$$
F(x)-(2-2/m)F(1-x)\le H(x)\le F(x),
$$

where $1-x$ is coordinatewise. Both inequalities hold on the whole polytope, including its boundary.

## Depends on

- [An entropy-maximizing law at fixed matching marginals](../matching-entropy/maximizing-law.md), for the law fiber and $H(x)$.

## Proof depends on

- [Refined pointwise lower bound](lower-bound.md)
- [Pointwise upper bound](upper-bound.md)

## Sources

- OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope*, [Theorem 1.1](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf) (unrefereed manuscript); [the proof `OAI.MatchingEntropyBounds.Refined.pointwise_entropy`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/Pointwise.lean#L18-L24).
- The [independent Comparator certificate](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L9262-L9296) records acceptance of that theorem by Lean and Nanoda on 10 October 2026 at `fd4aeeb2`. The theorem, its imported proof sources and their Lean and Mathlib pins are unchanged at `3344da59`.
