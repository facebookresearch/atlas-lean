# Hardy–Littlewood rearrangement inequality

Let $(\Omega,\mathcal{F},P)$ be a probability space. For a real random variable $X$, let $q_X$ be a [quantile function of the law of $X$](quantile-function/cdf-quantile.md), that is, $P(X\lt q_X(t))\le t\le P(X\le q_X(t))$ for every $t\in(0,1)$ (any two quantile functions of $X$ agree except at countably many $t$, so the integral below does not depend on the choice).

**Theorem (Hardy–Littlewood inequality).** For all random variables $X\in L^\infty(\Omega,\mathcal{F},P)$ and $Y\in L^1(\Omega,\mathcal{F},P)$ with quantile functions $q_X$ and $q_Y$, both $XY$ and $q_X q_Y$ are integrable and

$$
E[XY]\le\int_0^1 q_X(t)\,q_Y(t)\,dt.
$$

## Depends on

- [Quantile function of a real measure](quantile-function/cdf-quantile.md)

## Proof depends on

- [Has Law gen Inv cdf](has-law-gen-inv-cdf.md)

## Proof route

Assume first that $X$ and $Y$ are bounded. Adding constants to $X$ and $Y$ changes both sides by the same amount, because $\int_0^1 q_X(t)\,dt=E[X]$, so one may assume $X,Y\ge 0$. Then

$$
E[XY]=\int_0^\infty\int_0^\infty P(X>s,\ Y>u)\,ds\,du\le\int_0^\infty\int_0^\infty\min\bigl(P(X>s),P(Y>u)\bigr)\,ds\,du.
$$

If $U$ is uniformly distributed on $(0,1)$, then by inverse transform sampling ([the generalized inverse of the distribution function applied to a uniform variable has the original law](has-law-gen-inv-cdf.md)) and the fact that $q_X,q_Y$ agree almost everywhere with the generalized inverses, $q_X(U)$ and $q_Y(U)$ have the laws of $X$ and $Y$ and satisfy $P(q_X(U)>s,\ q_Y(U)>u)=\min\bigl(P(X>s),P(Y>u)\bigr)$, because both events are, up to null sets, upper intervals of $U$. Applying the same layer-cake identity to $q_X(U)\,q_Y(U)$ shows that the right side equals $\int_0^1 q_X(t)\,q_Y(t)\,dt$.

For general $Y\in L^1(\Omega,\mathcal{F},P)$, truncate by $Y_n=\max(\min(Y,n),-n)$, whose quantile function is $\max(\min(q_Y,n),-n)$. Because $\int_0^1|q_Y(t)|\,dt=E[|Y|]\lt\infty$, we have $|XY_n|\le\|X\|_\infty|Y|\in L^1(P)$ and $|q_X q_{Y_n}|\le\|X\|_\infty|q_Y|\in L^1(0,1)$, so dominated convergence yields the inequality in the limit as $n\to\infty$.

## Sources

- Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete Time*, 3rd revised and extended ed., de Gruyter, 2011, Appendix A.3 (Quantile functions, pp. 484–492).
