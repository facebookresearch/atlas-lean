# Stokes' theorem for cubical chains

Let $U$ be an open subset of $\mathbb{R}^n$ and let $k \ge 1$ be an integer. A $k$-cube in $U$ is a smooth map $c:[0,1]^k \to U$. A $k$-chain in $U$ is a finite real linear combination of $k$-cubes with real coefficients.

For $i = 1,\dots,k$ and $\rho \in \{0,1\}$, the face $c_{i,\rho}:[0,1]^{k-1} \to U$ is $c_{i,\rho}(t_1,\dots,t_{k-1}) = c(t_1,\dots,t_{i-1},\rho,t_i,\dots,t_{k-1})$. The boundary of a $k$-cube is $\partial c = \sum_{i=1}^k (-1)^i (c_{i,0} - c_{i,1})$, extended linearly to chains; the boundary of a $0$-chain is $0$.

Let $\alpha$ be a [$(k-1)$-form](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/global-forms.md) on $U$ and let $d\alpha$ denote its [exterior derivative](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/d.md). For a $k$-cube $c$ the pullback $c^*(d\alpha)$ equals $h(t)\,dt_1\wedge\cdots\wedge dt_k$ for a function $h$, and $\int_c d\alpha = \int_{[0,1]^k} h$; the integral extends linearly to chains, with the integral of a $0$-form $f$ over a point $\{x\}$ equal to $f(x)$.

Then $\int_c d\alpha = \int_{\partial c} \alpha$ for every $(k-1)$-form $\alpha$ on $U$ and every $k$-chain $c$ in $U$.

## Depends on

- [Smooth global forms](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/global-forms.md)
- [Exterior differentiation on global forms](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/d.md)

## Proof depends on

- [Interchanging the order of integration](../../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)

## Sources

- Reyer Sjamaar, Manifolds and Differential Forms, Cornell University lecture notes, revised 2017, [manifold.pdf](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf): §5.4, Theorem 5.11, pp. 70–71.
