# Sobolev membership of the sum of normalized tests

Let $n\ge 2$ be an integer and let $1<p<n$. Suppose that for each positive integer $i$, the real function $u_i\in W^{1,p}(\mathbb R^n)$ satisfies $0\le u_i\le 1$ Lebesgue-almost everywhere and

$$
\int_{\mathbb R^n}\bigl(|u_i|^p+|\nabla u_i|^p\bigr)\,dy\le 2^{-i},
$$

where $\nabla u_i$ is the weak gradient, its length is Euclidean, and the integral is with respect to Lebesgue measure. Then $\sum_{i=1}^{\infty}u_i$ converges to a finite value Lebesgue-almost everywhere, and its sum, defined to be zero on the exceptional null set, belongs to $W^{1,p}(\mathbb R^n)$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Completeness of Sobolev spaces on open domains](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Department of Mathematics, Aalto University, 2026 edition, [§4.2, Theorem 4.18, proof step (1), pp. 103–104](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=106); [§2.3, Theorem 2.24, almost-everywhere convergence case, pp. 45–46](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=48); §1.4, Theorem 1.15, for Sobolev norm completeness.
