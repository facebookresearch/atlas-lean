# Baum-Katz convergence rates in the law of large numbers

Baum and Katz characterized, through finite r-th moments, the summability of weighted deviation probabilities of partial sums at polynomial scales, unifying complete convergence and the Marcinkiewicz-Zygmund law.

**Theorem (Baum and Katz).** Let $X,X_1,X_2,\dots$ be independent identically distributed real random variables with partial sums $S_n$, and let $\alpha>1/2$ and $r\ge1$ with $\alpha r\ge1$.

1. If $E|X|^r<\infty$, then for every $\varepsilon>0$

$$
\sum_{n=1}^{\infty}n^{\alpha r-2}\,P\big(|S_n-n\mu|>\varepsilon n^{\alpha}\big)<\infty,
$$

where $\mu=EX$ if $\alpha\le1$ and $\mu=0$ if $\alpha>1$.
2. Conversely, if for some $\mu\in\mathbb{R}$ (with $\mu=0$ when $\alpha>1$) the series in 1 converges for every $\varepsilon>0$, then $E|X|^r<\infty$, and if $\alpha\le1$ then $\mu=EX$.

The case $\alpha=1$, $r=2$ is the Hsu-Robbins-Erdős theorem, and $\alpha r=1$ corresponds to the Marcinkiewicz-Zygmund strong law.

## Expansion

For part 1, separate large summands, controlled through the moment-tail equivalence $\sum_nn^{\alpha r-1}P(|X|>\delta n^\alpha)<\infty\iff E|X|^r<\infty$ (note the weight $n^{\alpha r-1}$, one power higher than in the series, because there are $n$ summands), from truncated sums, bounded through high-order moment inequalities for truncated centred variables. For part 2, symmetrization and Lévy-type maximal inequalities bound the probability that some single summand exceeds $2\varepsilon n^\alpha$ by a multiple of the probability of a large centred sum, giving the moment-tail series and hence $E|X|^r<\infty$; then the law of large numbers identifies the centre $\mu$ with $EX$ when $\alpha\le1$. Pages needed: the moment-tail series identity and a Rosenthal or Fuk-Nagaev bound for truncated sums.

## Depends on

- [Strong law for pairwise independent variables with bounded second moments](../strong-law-of-large-numbers/ae-tendsto-sum-div-sub-sum-integral-div.md)

## Proof depends on

- [Strong law for pairwise independent variables with bounded second moments](../strong-law-of-large-numbers/ae-tendsto-sum-div-sub-sum-integral-div.md)
- [Hsu-Robbins-Erdős theorem on complete convergence](hsu-robbins-erdos-complete-convergence.md)
- [Marcinkiewicz-Zygmund strong law of large numbers](marcinkiewicz-zygmund-strong-law.md)

## Sources

- L. E. Baum and M. Katz, Convergence rates in the law of large numbers, Transactions of the American Mathematical Society 120(1) (1965), 108-123, main theorem, <https://doi.org/10.1090/S0002-9947-1965-0198524-1>
