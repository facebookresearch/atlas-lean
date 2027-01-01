# Generalized median voter scheme

A generalized median voter scheme chooses, on a line, the smallest position at which the voters whose peaks lie weakly to its left form a coalition entitled to stop there; applied coordinate by coordinate it covers multidimensional grids, and medians with phantom voters are special cases.

**Setting.** Let $N=\{1,\dots,n\}$ and let $B=\{a,a+1,\dots,b\}$ be an integer interval with $a\le b$. On a closed real interval the same minimum formula applies if, for every coalition $S$, the set $\{\alpha:S\in\mathcal L(\alpha)\}$ is closed; with $\alpha_S$ its least element this is the [generalized median voter scheme on an interval](../../../mechanism-design/facility-location-without-money/generalized-median-voter-scheme-on-an-interval.md). Each voter reports a peak $p_i\in B$.

**Definition (left-coalition system).** A family $(\mathcal L(\alpha))_{\alpha\in B}$ with $\mathcal L(\alpha)\subseteq 2^N$ is a *left-coalition system* if:

1. each $\mathcal L(\alpha)$ is upward closed: $S\in\mathcal L(\alpha)$ and $S\subseteq T$ imply $T\in\mathcal L(\alpha)$;
2. $\mathcal L(\alpha)\subseteq\mathcal L(\beta)$ whenever $\alpha\le\beta$;
3. $\mathcal L(b)=2^N$, $N\in\mathcal L(a)$, and $\emptyset\notin\mathcal L(\alpha)$ for every $\alpha<b$.

**Definition (generalized median voter scheme).** The associated rule is

$$
g(p_1,\dots,p_n)=\min\{\alpha\in B : \{i\in N : p_i\le\alpha\}\in\mathcal L(\alpha)\}.
$$

On a box $B=\prod_{k=1}^K\{a_k,\dots,b_k\}$, a *generalized median voter scheme* is a rule $f=(g_1,\dots,g_K)$ whose $k$-th coordinate is a one-dimensional scheme applied to the $k$-th coordinates of the peaks. In one dimension the anonymous schemes are the medians of the $n$ reported peaks and $n-1$ fixed phantom positions in $B$. Equivalently, add two further fixed phantoms at $a$ and $b$ and take the median of all $2n+1$ positions.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Barberà, Gul and Stacchetti (1993), Generalized median voter schemes and committees, Journal of Economic Theory 61, 262-289](https://doi.org/10.1006/jeth.1993.1069)
- [Barberà, Massó and Neme (1997), Voting under constraints, Journal of Economic Theory 76, 298-321](https://doi.org/10.1006/jeth.1997.2301)
