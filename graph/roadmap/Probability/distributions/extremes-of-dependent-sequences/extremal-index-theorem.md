# Extremal index of a stationary sequence

For stationary sequences satisfying Leadbetter's mixing condition, the probability that the maximum stays below levels with expected exceedance count tau converges to exp(-theta tau) for a single constant theta in [0,1], the extremal index.

**Theorem (Leadbetter).** Let $(\xi_n)$ be strictly stationary with marginal distribution function $F$ and $M_n=\max_{i\le n}\xi_i$. Suppose that for every $\tau>0$ there are levels $u_n(\tau)$ with $n(1-F(u_n(\tau)))\to\tau$ and that $D(u_n(\tau))$ holds for every $\tau>0$. If $P(M_n\le u_n(\tau_0))$ converges for some $\tau_0>0$, then there is $\theta\in[0,1]$, not depending on $\tau$, such that

$$
\lim_{n\to\infty}P\big(M_n\le u_n(\tau)\big)=e^{-\theta\tau}\quad\text{for every }\tau>0 .
$$

If $\theta>0$ and $\hat M_n$ denotes the maximum of $n$ independent variables with distribution function $F$, then for $a_n>0$ and $b_n$, $P((M_n-b_n)/a_n\le x)\to H(x)$ with $H$ nondegenerate if and only if $P((\hat M_n-b_n)/a_n\le x)\to G(x)$ with $G$ nondegenerate, and then $H=G^{\theta}$.

## Expansion

The expansion uses the block approximation lemma under $D(u_n)$ to show that $\psi(\tau)=\lim_n -\log P(M_n\le u_n(\tau))$ satisfies $\psi(k\tau)=k\psi(\tau)$ and is monotone, hence linear $\psi(\tau)=\theta\tau$; existence of the limit for one $\tau_0$ propagates to all $\tau$. The comparison with independent maxima follows by applying this to $u_n=a_nx+b_n$. Needed pages: the definition of the extremal index and a lemma that monotone additive functions on $(0,\infty)$ are linear.

## Depends on

- [Extremal types theorem for stationary sequences](extremal-types-theorem-for-stationary-sequences.md)
- [A moving cutoff for an IID maximum](../distribution-functions/extreme-value-distributions/maxima-tail-criterion.md)

## Proof depends on

- [Extremal types theorem for stationary sequences](extremal-types-theorem-for-stationary-sequences.md)
- [A moving cutoff for an IID maximum](../distribution-functions/extreme-value-distributions/maxima-tail-criterion.md)

## Sources

- M. R. Leadbetter, Extremes and local dependence in stationary sequences, Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete 65 (1983), 291-306, extremal index theorem, <https://doi.org/10.1007/BF00532484>
- M. R. Leadbetter, G. Lindgren and H. Rootzén, Extremes and Related Properties of Random Sequences and Processes, Springer Series in Statistics, Springer (1983), Chapter 3 (Maxima of Stationary Sequences), <https://doi.org/10.1007/978-1-4612-5449-2>
