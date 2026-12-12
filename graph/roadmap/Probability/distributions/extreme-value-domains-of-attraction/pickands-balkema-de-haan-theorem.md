# Pickands-Balkema-de Haan theorem

Conditional excesses over a high threshold are uniformly approximated by a generalized Pareto law exactly when the distribution lies in a maximum domain of attraction.

**Theorem (Pickands; Balkema and de Haan).** Let $F$ be a distribution function with right endpoint $x_F\in(-\infty,\infty]$ and let $X\sim F$. For $\gamma\in\mathbb{R}$ let $G_\gamma$ be the generalized extreme value distribution function: $G_0(x)=\exp(-e^{-x})$ for $x\in\mathbb{R}$, and for $\gamma\ne0$, $G_\gamma(x)=\exp\big(-(1+\gamma x)^{-1/\gamma}\big)$ when $1+\gamma x>0$, extended by $G_\gamma(x)=0$ for $x\le-1/\gamma$ if $\gamma>0$ and by $G_\gamma(x)=1$ for $x\ge-1/\gamma$ if $\gamma<0$. Let $H_\gamma$ be the generalized Pareto distribution function: $H_0(x)=1-e^{-x}$ for $x\ge0$, and for $\gamma\ne0$, $H_\gamma(x)=1-(1+\gamma x)^{-1/\gamma}$ for $x\ge0$ with $1+\gamma x>0$, extended by $H_\gamma(x)=1$ for $x\ge-1/\gamma$ when $\gamma<0$; $H_\gamma(x)=0$ for $x<0$. Then $F$ lies in the maximum domain of attraction of $G_\gamma$ if and only if there is a positive function $\sigma$ on $(-\infty,x_F)$ such that

$$
\lim_{u\uparrow x_F}\ \sup_{0\le x<x_F-u}\Big|P(X-u\le x\mid X>u)-H_\gamma\big(x/\sigma(u)\big)\Big|=0 .
$$

Here $P(X-u\le x\mid X>u)=(F(u+x)-F(u))/(1-F(u))$ is defined for $u<x_F$.

## Expansion

The expansion should first state the excess distribution $F_u$ and the generalized Pareto family as definition pages, then prove pointwise convergence $\bar F(u+x\sigma(u))/\bar F(u)\to1-H_\gamma(x)$ from the domain-of-attraction tail conditions (Gnedenko's characterization), and finally upgrade to uniform convergence using monotonicity and continuity of $H_\gamma$ (a Pólya-type lemma). The converse direction recovers the tail ratio condition from the uniform approximation by evaluating at fixed scaled points.

## Depends on

- [Maximum domain of attraction](../distribution-functions/extreme-value-distributions/maxima-attraction.md)
- [Generalized Pareto distribution function](../distribution-functions/extreme-value-distributions/threshold-gpd.md)

## Proof depends on

- [Maximum domain of attraction](../distribution-functions/extreme-value-distributions/maxima-attraction.md)
- [Generalized Pareto distribution function](../distribution-functions/extreme-value-distributions/threshold-gpd.md)
- [Gnedenko's characterization of maximum domains of attraction](gnedenko-max-domain-characterization.md)

## Sources

- A. A. Balkema and L. de Haan, Residual life time at great age, Annals of Probability 2(5) (1974), 792-804, main theorem, <https://doi.org/10.1214/aop/1176996548>
- J. Pickands III, Statistical inference using extreme order statistics, Annals of Statistics 3(1) (1975), 119-131, generalized Pareto approximation theorem, <https://doi.org/10.1214/aos/1176343003>
