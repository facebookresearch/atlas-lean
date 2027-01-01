# Shorrocks' generalized Lorenz theorem

One income distribution has a generalized Lorenz curve everywhere above another exactly when every utilitarian welfare function with an increasing concave utility of income weakly prefers it.

**Setting.** Let $F$ and $G$ be distribution functions on $[0,\infty)$ with finite means, and $GL_F$, $GL_G$ their generalized Lorenz curves on $[0,1]$. For finite populations $x\in\mathbb{R}^n_{\ge 0}$ and $y\in\mathbb{R}^m_{\ge 0}$ use their empirical distributions, so sizes may differ.

**Theorem (Shorrocks 1983).** The following are equivalent:

- $GL_F(p)\ge GL_G(p)$ for every $p\in[0,1]$;
- for every nondecreasing concave $U:[0,\infty)\to\mathbb{R}$,

    $$
    \int U\,dF\ \ge\ \int U\,dG .
    $$

For equal population sizes $n=m$, both are equivalent to $W(x)\ge W(y)$ for every symmetric, nondecreasing, Schur-concave $W:\mathbb{R}^n_{\ge 0}\to\mathbb{R}$.

**Conventions.** Integrals of nondecreasing concave $U$ are well defined in $(-\infty,\infty]$ when means are finite, since $U$ is bounded above by an affine function and bounded below on $[0,\infty)$ by $U(0)$. When $\mu(F)=\mu(G)>0$ the condition reduces to Lorenz dominance. The relation is second-order stochastic dominance.

## Depends on

- [Generalized Lorenz curve](generalized-lorenz-curve.md)

## Proof depends on

- [Generalized Lorenz curve](generalized-lorenz-curve.md)

## Sources

- Shorrocks, A. F. (1983). [Ranking Income Distributions](https://doi.org/10.2307/2554117). Economica 50, 3.
