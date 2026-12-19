# Transfer of large deviation principles through exponentially good approximations

If random variables are approximated, at a superexponential rate in probability, by families each satisfying a large deviation principle, then the original family satisfies a large deviation principle with a limiting rate function.

**Theorem (exponentially good approximations).** Let $(\mathcal X,d)$ be a metric space and let $Z_n$, $Z_{n,m}$ ($n,m\ge1$) be $\mathcal X$-valued random variables, defined on common probability spaces for each $n$, such that for every $\delta>0$

$$
\lim_{m\to\infty}\limsup_{n\to\infty}\frac1n\log P\big(d(Z_{n,m},Z_n)>\delta\big)=-\infty .
$$

Suppose that for every $m$ the laws of $(Z_{n,m})_{n\ge1}$ satisfy a large deviation principle with speed $n$ and rate function $I_m$. Define $I(x)=\sup_{\delta>0}\liminf_{m\to\infty}\inf_{y\in B(x,\delta)}I_m(y)$. If $I$ is a good rate function and $\inf_{x\in F}I(x)\le\limsup_{m\to\infty}\inf_{x\in F}I_m(x)$ for every closed $F\subset\mathcal X$, then the laws of $(Z_n)$ satisfy the large deviation principle with rate $I$. In particular, if $Z_{n,m}=\tilde Z_n$ does not depend on $m$ (exponential equivalence), then $(Z_n)$ and $(\tilde Z_n)$ satisfy the same large deviation principle.

## Expansion

For an open ball $B(x,2\delta)$, the lower bound uses $P(Z_n\in B(x,2\delta))\ge P(Z_{n,m}\in B(x,\delta))-P(d(Z_{n,m},Z_n)>\delta)$ and the superexponential approximation to drop the error term; the definition of $I$ then gives the weak lower bound. The upper bound uses the inclusion $\{Z_n\in F\}\subset\{Z_{n,m}\in F^\delta\}\cup\{d>\delta\}$ for closed $F$, the upper bounds for $Z_{n,m}$ on closed neighbourhoods and the assumed inequality of infima. Goodness of $I$ and exponential tightness complete the argument. Pages needed: the weak LDP from local bounds on balls.

## Depends on

- [Large deviation principle for a sequence of measures](../large-deviation-principle/satisfies-ldp.md)

## Proof depends on

- [Large deviation principle for a sequence of measures](../large-deviation-principle/satisfies-ldp.md)
- [Large deviation principle from bounds on measurable sets](../large-deviation-principle/satisfies-ldp-of-borel-bounds.md)

## Sources

- A. Dembo and O. Zeitouni, Large Deviations Techniques and Applications, 2nd ed., Applications of Mathematics 38, Springer (1998), Chapter 4 (General Principles), Section 4.2.2, Theorems 4.2.13 and 4.2.16, <https://doi.org/10.1007/978-1-4612-5320-4>
