# Interior regularity for the maximal Dirac domain

Let $D$ be the Dirac operator of a Hermitian Dirac bundle $S$ on a smooth
Riemannian manifold $M$ of positive dimension without boundary.
For $u\in\operatorname{dom}D_{\max}$ and any integer $k\ge0$,

$$
D_{\max}u\in H^k_{\mathrm{loc}}(M,S)\quad\Longrightarrow\quad
u\in H^{k+1}_{\mathrm{loc}}(M,S).
$$

If $D_{\max}u$ is smooth then $u$ has a smooth representative.

## Depends on

- [Minimal and maximal domains of a Dirac operator](minimal-and-maximal-dirac-domains.md)
- [Integer Sobolev spaces of bundle sections](weak-sobolev-sections.md)

## Proof depends on

- [Dirac symbol, ellipticity and formal adjoints](../dirac-operator-ellipticity-and-self-adjointness.md)
- [Local elliptic Sobolev regularity](../../../../../Analysis/operator-theory/elliptic-pseudodifferential-operators/global-elliptic-sobolev-regularity.md), for the scalar second-order principal part of $D^2$, starting at Sobolev order $-1$.
- [Sobolev mapping property of pseudodifferential operators](../../../../../Analysis/operator-theory/pseudodifferential-calculus/sobolev-boundedness-of-pseudodifferential-operators.md), for first-order terms localized in a chart.
- [Smooth representative from all local Sobolev orders](../../../../../Analysis/function-spaces/sobolev-embedding-theorem/smooth-representative-from-all-local-sobolev-orders.md), for real and imaginary parts of the components.
- [Smooth partitions of unity](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)

## Expansion

Separate the comparison of bundle and coordinate Sobolev norms, the scalar principal part of $D^2$ in each chart, and the first-order matrix remainder. The local induction needs the mapping into $H^{-1}$ at the first step and the passage from all integer orders to smoothness at the end.

## Sources

- C. Bär and W. Ballmann, [*Boundary value problems for elliptic differential operators of first order*](https://arxiv.org/pdf/1101.1196v2), Surveys in Differential Geometry 17 (2012), arXiv:1101.1196v2, §2, p. 18 and (23), p. 20.
- C. Bär and W. Ballmann, [*Guide to Elliptic Boundary Value Problems for Dirac-Type Operators*](https://arxiv.org/pdf/1307.3021v2), Arbeitstagung Bonn 2013 (2016), arXiv:1307.3021v2, §2.3, p. 4, and §3.1, pp. 5–6.
