# First ladder-height tail from the renewal function

Let $(S_k)_{k\ge0}$ be a real random walk starting at $S_0=0$ with independent, identically distributed increments $X_k=S_k-S_{k-1}$, $k\ge1$, of continuous symmetric probability density $f$ on $\mathbb R$. Write $T_0=0$ and let $T_{m+1}$ be the first integer time after $T_m$ with position strictly greater than $S_{T_m}$, for each integer $m\ge0$. A missing epoch and all subsequent epochs are assigned $+\infty$. In this setting all these epochs are finite almost surely. Write $H=S_{T_1}$ and, for real $y\ge0$, let $U(y)=\sum_{m\ge0}\mathbb P(T_m<\infty,\ S_{T_m}\le y)$, with the position evaluated only for finite epochs. The term $m=0$ contributes one, including at $y=0$.

For every real $\delta\ge0$,

$$
\mathbb P(H>\delta)=\int_0^\infty f(\delta+y)U(y)\,dy.
$$

The right-hand side is the nonnegative Lebesgue integral, takes values in $[0,1]$, and equals one at $\delta=0$.

## Proof sketch

The Sparre Andersen survival probabilities tend to zero, so $T_1$ is finite almost surely. Restarting at each ladder epoch gives the same property for all subsequent epochs. For real $y\ge0$ let $V(y)=\sum_{k\ge0}\mathbb P(k<T_1,\ -S_k\le y)$ be the expected number of pre-passage deficits at most $y$. For a fixed integer $k\ge1$, reverse the first $k$ increments and let $R_0=0$ and $R_j=S_k-S_{k-j}$ for $1\le j\le k$. The event $k<T_1$ says that $R_k$ is the minimum of $R_0,\ldots,R_k$; there are no ties almost surely. By symmetry and reversal, $(-R_j)_{j=0}^k$ has the original walk law through time $k$. Thus the summand in $V(y)$ is the probability that $S_k$ is a strict ascending record of height at most $y$. Summing over $k$, including the zeroth record, gives $V(y)=U(y)$.

On $\{k<T_1\}$, conditional on the positions through time $k$, the probability that the next position exceeds $\delta$ is $\int_{-S_k}^{\infty}f(\delta+y)\,dy$. Since $\delta\ge0$, such a jump is necessarily the first positive passage. Sum over the disjoint passage times and interchange the nonnegative sum, expectation and integral to obtain the integral against $V(y)=U(y)$. At $\delta=0$, the left-hand side is one because the passage is finite and strict.

## Depends on

- [Ladder epochs, ladder heights, and first-passage survival time](../fluctuation-theory-and-sparre-andersen/ladder-epochs-and-ladder-heights.md)
- [Ascending ladder renewal function](pollaczek-spitzer-ladder-renewal-transform.md)
- [Integration](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Sparre Andersen universal survival theorem](../fluctuation-theory-and-sparre-andersen/sparre-andersen-universal-survival-theorem.md)
- [Record values, record times, and record ages of a random walk](../levy-arcsine-and-record-universality/record-times-and-record-ages-of-random-walks.md)
- [Independence of random variables](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Integration](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) — interchange of nonnegative integrals and sums.

## Sources

- J. Pitman and W. Tang, *Extreme order statistics of random walks*, Ann. Inst. H. Poincaré Probab. Statist. 59 (2023), 97–116, [arXiv:2007.13991v2](https://arxiv.org/pdf/2007.13991v2), authors' version: reversal identity preceding Eq. (1.7) and the stopped occupation function in Theorem 1.3, p. 3; the strict ascending ladder sequence in Proposition 2.3, p. 9; and the identification of the occupation function with the ascending renewal function in §3.4, p. 13. The displayed tail is derived from that occupation representation by conditioning on the final jump. At a positive cutoff the open and closed occupation conventions agree because each positive-time position is atomless; the value at the single cutoff zero does not affect the integral.
