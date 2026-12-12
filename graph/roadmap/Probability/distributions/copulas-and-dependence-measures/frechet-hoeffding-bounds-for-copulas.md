# Fréchet-Hoeffding bounds for copulas

Every copula lies between the lower Fréchet-Hoeffding bound max(u_1+...+u_d-d+1,0) and the upper bound min(u_1,...,u_d); the upper bound is the comonotone copula and the lower bound is a copula only in dimension two.

**Theorem (Fréchet-Hoeffding bounds).** Let $d\ge2$ and let $C:[0,1]^d\to[0,1]$ be a $d$-dimensional copula, i.e. the distribution function of a random vector with uniform margins on $[0,1]$. Then for every $u=(u_1,\dots,u_d)\in[0,1]^d$,

$$
W_d(u)=\max\Big(\sum_{i=1}^du_i-d+1,\ 0\Big)\ \le\ C(u)\ \le\ \min(u_1,\dots,u_d)=M_d(u).
$$

$M_d$ is a copula (the law of $(V,\dots,V)$ for $V$ uniform); $W_2$ is a copula (the law of $(V,1-V)$); for $d\ge3$, $W_d$ is not a copula, but for every $u\in[0,1]^d$ there is a copula $C$ with $C(u)=W_d(u)$. Consequently every distribution function $H$ on $\mathbb{R}^d$ with marginal distribution functions $F_1,\dots,F_d$ satisfies $\max(\sum_iF_i(x_i)-d+1,0)\le H(x)\le\min_iF_i(x_i)$.

## Expansion

The upper bound is monotonicity of probability, $P(\bigcap_i\{U_i\le u_i\})\le P(U_j\le u_j)$, and the lower bound is the union bound applied to complements. The statements about $M_d$ and $W_2$ are explicit constructions; failure of $W_d$ for $d\ge3$ follows by computing the $W_d$-volume of $[1/2,1]^d$, which is $1-d/2<0$. Pointwise sharpness requires constructing, for each $u$, a copula attaining $W_d(u)$. The joint distribution consequence follows by Sklar's representation.

## Depends on

- [Bivariate copula](../distribution-functions/copulas/is-copula.md)
- [Sklar's theorem for continuous margins](../distribution-functions/copulas/exists-unique-is-copula-measure-real-iic.md)

## Proof depends on

- [Bivariate copula](../distribution-functions/copulas/is-copula.md)
- [Sklar's theorem for continuous margins](../distribution-functions/copulas/exists-unique-is-copula-measure-real-iic.md)
- [The minimum `min u v` is a copula](../distribution-functions/copulas/is-copula-min.md)

## Sources

- R. B. Nelsen, An Introduction to Copulas, 2nd ed., Springer Series in Statistics, Springer (2006), Chapter 2 (Definitions and Basic Properties), Theorem 2.2.3 and Section 2.10, <https://doi.org/10.1007/0-387-28678-0>
