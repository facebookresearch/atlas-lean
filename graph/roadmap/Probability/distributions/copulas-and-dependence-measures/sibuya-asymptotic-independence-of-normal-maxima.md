# Sibuya's asymptotic independence of bivariate normal maxima

Componentwise maxima of a bivariate normal sample with correlation below one are asymptotically independent: their normalized limit is the product of two Gumbel laws.

**Theorem (Sibuya).** Let $(X_i,Y_i)_{i\ge1}$ be independent copies of a bivariate normal vector with standard normal margins and correlation $\rho\in[-1,1)$. Let $M_n^X=\max_{i\le n}X_i$, $M_n^Y=\max_{i\le n}Y_i$ and let $a_n,b_n$ be the univariate Gumbel norming constants for the standard normal law. Then for all $x,y\in\mathbb{R}$,

$$
P\big(a_n(M_n^X-b_n)\le x,\ a_n(M_n^Y-b_n)\le y\big)\to\exp(-e^{-x})\exp(-e^{-y}).
$$

More generally, if $(X,Y)$ has marginal distribution functions $F,G$ in maximum domains of attraction with norming levels $u_n(x)$, $v_n(y)$, then the bivariate maxima converge to the product of the marginal limits if and only if $n\,P(X>u_n(x),Y>v_n(y))\to0$ for all $x,y$ with nondegenerate marginal limits.

## Expansion

The bivariate distribution of the maxima is $P(X\le u_n,Y\le v_n)^n$, and inclusion-exclusion reduces convergence to the limit of $nP(X>u_n,Y>v_n)$, which yields the general criterion. For the normal case one bounds the joint upper tail: with $u_n\to\infty$, $P(X>u_n,Y>u_n)=o(1-\Phi(u_n))$ when $\rho<1$, because the conditional law of $Y$ given $X>u_n$ concentrates near $\rho u_n<u_n$. Pages needed: the joint tail estimate for the bivariate normal and the bivariate extreme-value criterion.

## Depends on

- [Three types of normalized maxima](../distribution-functions/extreme-value-distributions/gev-types.md)
- [Upper tail dependence coefficient and extremal correlation](../../infinite-divisibility-regular-variation/multivariate-regular-variation-extremal-graphs/tail-dependence-coefficient-and-extremal-correlation.md)

## Proof depends on

- [Three types of normalized maxima](../distribution-functions/extreme-value-distributions/gev-types.md)
- [Upper tail dependence coefficient and extremal correlation](../../infinite-divisibility-regular-variation/multivariate-regular-variation-extremal-graphs/tail-dependence-coefficient-and-extremal-correlation.md)

## Sources

- M. Sibuya, Bivariate extreme statistics, I, Annals of the Institute of Statistical Mathematics 11 (1960), 195-210, asymptotic independence of normal maxima, <https://doi.org/10.1007/BF01682329>
- L. de Haan and A. Ferreira, Extreme Value Theory: An Introduction, Springer (2006), Chapter 6 (Basic Theory), <https://doi.org/10.1007/0-387-34471-3>
