# Radius-weighted subsphere block and terminal estimates

A single universal constant controls both the width cost of one Gaussian block and the radius decay of terminal angular success.

For natural $d,n$, an [affine test](../models/subsphere-tests-and-fixed-horizon-streams.md) is an $n$-dimensional linear subspace $V\subseteq\mathbb R^d$, a center $a\in V^\perp$, and a real $r>0$ with $\|a\|^2+r^2=1$. For a function $g:S^{d-1}\to[0,\infty]$, set

$$
\|g\|_{d,n}=\sup_{V,a,r}r^{d/16}\int^{\!-}g(a+ru)\,d\sigma_V(u),
$$

where $\sigma_V$ is normalized sphere volume on the unit sphere of $V$ (the zero measure when $\dim V=0$), and the integral is the extended nonnegative lower integral. The supremum over an empty test family is zero.

There are a real $C\ge1$ and a natural $d_0$ such that for every $d\ge d_0$ both estimates below hold. The dimension range in each is the real inequality $d/2\le n\le d$ for natural $n$. Put $k=\lfloor d/16\rfloor$.

**Block.** Let $W\ge1$ be real and $I$ a nonempty finite type with $|I|\le W$. For each $i\in I$ take measurable $g_i:S^{d-1}\to[0,\infty]$ with $g_i\le1$ and measurable $\kappa_i:(\mathbb R^d)^k\times\mathbb R^k\to[0,\infty]$ with $\sum_i\kappa_i(X,y)\le1$ for every $(X,y)$. Here $X$ is an array of $k$ independent standard Gaussian rows and $Xs=(\langle X_j,s\rangle)_j$ is the exact label array. Define $b(s)=\int^{\!-}\sum_i\kappa_i(X,Xs)g_i(s)\,d\gamma_k(X)$, where $\gamma_k$ is the product row law. Then

$$
\|b\|_{d,n}\le W^{1/k}C^d\sup_{i\in I}\|g_i\|_{d,n-2}.
$$

In the index $n-2$, subtraction is natural (truncated). The exponent $1/k$ is real, as are $d/16$ in the definition of the functional and in the terminal exponent below. The inequality is in the extended nonnegative reals.

**Terminal.** For every probability measure $\pi$ on the unit sphere in $\mathbb R^d$ and every real $\varepsilon>0$, let $q(s)=\pi\{y:\arccos\langle y,s\rangle\le\varepsilon\}$. Then

$$
\|q\|_{d,n}\le C^d\varepsilon^{d/16}.
$$

This uses the full version of the theorem: no upper restriction on the positive terminal radius and no learner or stopping rule in the block statement.

## Expansion

State the Gaussian reconstruction on a single affine test, the polynomial mass bound for its weighted continuation, the Gaussian routing inequality, and the angular-cap bound averaged over a terminal output law. The terminal estimate must allow the entire positive radius range.

## Depends on

- [Affine subsphere tests and fixed-horizon Gaussian streams](../models/subsphere-tests-and-fixed-horizon-streams.md)
- [Upper bounds for the weighted functional](../radius-weighted-functional-le-iff.md)
- [Sphere law](../sphere-law.md)
- [Angular error](../angular-error.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Unit Sphere](../unit-sphere.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)
- [Standard Gaussian measure via its density](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)

## Proof depends on

- [Mass of an affine test event](../law-apply.md)
- [Positive-dimensional affine test probability](../is-probability-measure-law.md)

## Sources

- [Pinned solution: `OAI.SubsphereCurrent.Weighted.radius_weighted_full_estimate`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Estimates/Weighted.lean#L233-L244).
- [Affine tests, radius functional, block and terminal inputs](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean#L120-L174); [exact joint proposition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean#L185-L199).
