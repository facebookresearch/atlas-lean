# Quantile representation on an atomless probability space

Let $(\Omega,\mathcal{F},P)$ be an [atomless](../../../../MeasureTheory/measures/atomless-measures/is-atomless.md) probability space (every $A\in\mathcal{F}$ with $P(A)>0$ contains some $B\in\mathcal{F}$ with $0\lt P(B)\lt P(A)$) and let $X\colon\Omega\to\mathbb{R}$ be a random variable with [quantile function](quantile-function/cdf-quantile.md) $q_X\colon(0,1)\to\mathbb{R}$.

**Theorem.** There exists a random variable $U\colon\Omega\to(0,1)$ uniformly distributed on $(0,1)$ under $P$ such that

$$
X = q_X(U) \qquad P\text{-almost surely}.
$$

Consequently, whenever $X\in L^\infty(\Omega,\mathcal{F},P)$ and $Y\in L^1(\Omega,\mathcal{F},P)$, the random variable $\tilde Y = q_Y(U)$ has the same distribution as $Y$ and achieves equality $E[X\tilde Y] = \int_0^1 q_X(t)\,q_Y(t)\,dt$ in the [Hardy–Littlewood rearrangement inequality](hardy-littlewood-rearrangement-inequality.md).

## Depends on

- [Atomless measure](../../../../MeasureTheory/measures/atomless-measures/is-atomless.md)
- [Quantile function of a real measure](quantile-function/cdf-quantile.md)
- [Hardy–Littlewood rearrangement inequality](hardy-littlewood-rearrangement-inequality.md)

## Proof depends on

- [Has Law gen Inv cdf](has-law-gen-inv-cdf.md)

## Proof route

Write $F_X$ for the distribution function of $X$. On the atomless space $(\Omega,\mathcal{F},P)$, for each jump point $x$ of $F_X$ with $P(X=x) > 0$, use atomlessness to construct a random variable uniformly distributed on $(F_X(x-), F_X(x)]$ on the event $\lbrace X = x\rbrace$, and set $U = F_X(X)$ on the complement of the union of the countable set of atoms of the law of $X$. Then $U$ is uniformly distributed on $(0,1)$ and $q_X(U) = X$ almost surely; by inverse transform sampling ([the generalized inverse of the distribution function applied to a uniform variable has the original law](has-law-gen-inv-cdf.md)), $\tilde Y = q_Y(U)$ has the law of $Y$, and for $X\in L^\infty$ and $Y\in L^1$ both expectations are finite and equal $\int_0^1 q_X(t)\,q_Y(t)\,dt$.

## Sources

- Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete Time*, 3rd revised and extended ed., de Gruyter, 2011, Appendix A.3 (Quantile functions, pp. 484–492).
