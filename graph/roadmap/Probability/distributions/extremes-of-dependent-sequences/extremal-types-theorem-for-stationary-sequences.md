# Extremal types theorem for stationary sequences

Under Leadbetter's long-range mixing condition D(u_n), every nondegenerate limit of normalized maxima of a stationary sequence is of extreme-value type, and with local anti-clustering D'(u_n) maxima behave as in the independent case.

**Theorem (Leadbetter).** Let $(\xi_n)_{n\ge1}$ be a strictly stationary real sequence with marginal distribution function $F$ and $M_n=\max_{i\le n}\xi_i$. For real levels $u_n$, condition $D(u_n)$ holds if there are $\alpha_{n,l}$ with $\alpha_{n,l_n}\to0$ for some $l_n=o(n)$ such that for all $1\le i_1<\dots<i_p<j_1<\dots<j_q\le n$ with $j_1-i_p\ge l$,

$$
\Big|P\big(\max_{r\le p}\xi_{i_r}\le u_n,\ \max_{s\le q}\xi_{j_s}\le u_n\big)-P\big(\max_{r\le p}\xi_{i_r}\le u_n\big)P\big(\max_{s\le q}\xi_{j_s}\le u_n\big)\Big|\le\alpha_{n,l}.
$$

1. If $P((M_n-b_n)/a_n\le x)\to G(x)$ for some $a_n>0$, $b_n$ and nondegenerate $G$, and $D(a_nx+b_n)$ holds for every real $x$, then $G$ is of Gumbel, Fréchet or reversed Weibull type.
2. If $D(u_n)$ holds together with $D'(u_n)$, namely $\limsup_n n\sum_{j=2}^{\lfloor n/k\rfloor}P(\xi_1>u_n,\xi_j>u_n)\to0$ as $k\to\infty$, then for $\tau\in[0,\infty)$ one has $P(M_n\le u_n)\to e^{-\tau}$ if and only if $n(1-F(u_n))\to\tau$.

## Expansion

The proof splits $\{1,\dots,n\}$ into $k$ blocks separated by gaps of length $l_n$ and uses $D(u_n)$ to show $P(M_n\le u_n)-P(M_{\lfloor n/k\rfloor}\le u_n)^k\to0$; this block lemma makes $G$ max-stable, and the classification of max-stable laws gives part 1. Part 2 uses $D'(u_n)$ to bound double exceedances inside a block, so that $P(M_{\lfloor n/k\rfloor}>u_n)\approx(n/k)(1-F(u_n))$. Pages needed: the definition of $D(u_n)$ and $D'(u_n)$, the block approximation lemma, and the characterization of max-stable distributions.

## Depends on

- [Three types of normalized maxima](../distribution-functions/extreme-value-distributions/gev-types.md)

## Proof depends on

- [Three types of normalized maxima](../distribution-functions/extreme-value-distributions/gev-types.md)
- [A moving cutoff for an IID maximum](../distribution-functions/extreme-value-distributions/maxima-tail-criterion.md)

## Sources

- M. R. Leadbetter, On extreme values in stationary sequences, Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete 28 (1974), 289-303, extremal types theorem under condition D(u_n), <https://doi.org/10.1007/BF00532947>
- M. R. Leadbetter, G. Lindgren and H. Rootzén, Extremes and Related Properties of Random Sequences and Processes, Springer Series in Statistics, Springer (1983), Chapter 3 (Maxima of Stationary Sequences), <https://doi.org/10.1007/978-1-4612-5449-2>
