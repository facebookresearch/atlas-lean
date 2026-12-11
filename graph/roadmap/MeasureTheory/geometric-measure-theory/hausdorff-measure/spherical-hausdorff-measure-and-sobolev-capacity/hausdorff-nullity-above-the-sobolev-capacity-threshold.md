# Hausdorff nullity above the Sobolev capacity threshold

Suppose $1<p<n$ and $E\subseteq\mathbb R^n$. If $\operatorname{Cap}_p(E)=0$, then for every real $s>n-p$,

$$
\mathcal S^s(E)=0.
$$

Here $\mathcal S^s$ is obtained from covers by open Euclidean balls, with cost $r^s$ for a ball of radius $r$.

Here the inhomogeneous capacity is the infimum of

$$
\int_{\mathbb R^n}\bigl(|u(y)|^p+|\nabla u(y)|^p\bigr)\,dy
$$

over real $u\in W^{1,p}(\mathbb R^n)$ such that $u\ge1$ Lebesgue-almost everywhere on some open set containing $E$. The gradient is weak, its length is Euclidean, and an empty admissible class has infimum $+\infty$.

## Depends on

- [Spherical Hausdorff measure from ball radii](spherical-hausdorff-measure-from-ball-radii.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Hausdorff-null exceptional set for local integrals](hausdorff-null-exceptional-set-for-local-integrals.md): applied to $|\nabla u|^p$ for the sum $u$ of the admissible tests, first for $n-p<s<n$.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): controls a mean absolute oscillation by its $p$-mean.
- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md): on the unit ball, followed by scaling, bounds the difference of the averages over two successive concentric dyadic balls.
- [Completeness of Sobolev spaces on open domains](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): bounded Sobolev partial sums admit weakly convergent subsequences in the range $1<p<n$.

## Expansion

Supply the normalized admissible-test construction and its almost-everywhere limit in Theorem 4.18 (pp. 103–104, using Remark 4.2 and Theorem 2.24), together with the dyadic-average contradiction on pp. 104–105.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.2, Theorem 4.18 and proof, pp. 103–105](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=106); [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95) and [§4.2, Definition 4.15, p. 101](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=104) for notation. The proof uses [§2.3, Theorem 2.24, p. 45](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=48), [§4.1, Remark 4.2, p. 93](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=96) and [§5.3, Theorem 5.25, p. 136](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=139).
