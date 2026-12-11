# Cautious polygonal approximation of a computable curve

Let $f:[0,1]\to\mathbb R^n$ be computable. Let $M$ compute $f$, and let $m:\mathbb N\to\mathbb N$ be a computable modulus of uniform continuity: $|s-t|\le 2^{-m(r)}$ implies $\lVert f(s)-f(t)\rVert\le 2^{-r}$ for all $s,t\in[0,1]$ and $r\in\mathbb N$.

For a precision $r$, sample at $a_i=i2^{-m(r)}$ for $0\le i\le 2^{m(r)}$. Use $M$ to compute rational points $x_i$ satisfying

$$
\lVert x_i-f(a_i)\rVert\le 2^{-(r+m(r)+1)}.
$$

Form the collection of samples $x_i$ (repetitions are allowed). The *cautious polygonal approximator* $\pi_{M,m}(r)$ returns a longest path in a minimum Euclidean spanning tree of those samples, rather than prescribing the edges by parameter order.

## Depends on

- [Computable parametrizations in the bit model](bit-computable-parametrizations.md)
- [Minimum spanning trees via graphs on the whole vertex set](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/minimum-weight-outgoing-edges-and-mst-uniqueness/is-minimum-spanning-tree-iff.md)

## Proof depends on

None.

## Sources

- X. Gu, J. H. Lutz and E. Mayordomo, [“Curves that must be retraced”](https://doi.org/10.1016/j.ic.2011.01.004), *Information and Computation* **209** (2011), 992–1006, [Construction 4.1 and the definition of a modulus of uniform continuity in §3](https://arxiv.org/abs/0802.4312v2).
