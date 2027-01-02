# Compactness of the radial Sobolev embedding on $\mathbb R^3$

For every real $q$ with $2<q<6$, the inclusion of the real radial subspace
of $H^1(\mathbb R^3)=W^{1,2}(\mathbb R^3)$ into $L^q(\mathbb R^3)$ is compact.
That is, every sequence $(u_j)$ in this subspace with

$$
\sup_j\int_{\mathbb R^3} (|u_j|^2+|\nabla u_j|^2)\,dx < \infty
$$

has a subsequence converging in $L^q$ norm. Radial means having a representative
that depends only on the distance to the origin; no monotonicity is assumed.
The gradient is weak and all norms use Lebesgue measure.

## Depends on

- [Radial functions](../../../Analysis/function-spaces/radial-sobolev-embedding/is-radial.md)
- [Sobolev space on Euclidean space](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Sobolev inequality on Euclidean space](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-inequality-rn.md): $n=3$, $p=2$, with target exponent $6$.
- [Hölder's inequality](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): interpolation between $2$ and $6$.
- [Rellich–Kondrachov compactness on bounded domains](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md): restrict to balls.

## Expansion

Isolate the radial decay estimate and the resulting uniform control of the
$L^q$ tails outside large balls. Local compactness alone does not give
convergence on the whole space.

Source check: verify the open range of exponents for compactness in dimension three.

## Sources

- M. Willem, *Minimax Theorems*, Birkhäuser (1996), Corollary 1.26, dimension three (not read; unverified).
