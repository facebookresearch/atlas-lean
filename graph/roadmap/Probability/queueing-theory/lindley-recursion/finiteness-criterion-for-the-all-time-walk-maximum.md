# Finiteness of the walk supremum for service-minus-interarrival increments

Let $U_1,U_2,\ldots,V_1,V_2,\ldots$ be mutually independent, finite nonnegative random variables. Assume the $U_i$ have a common law and the $V_i$ have a common law, not necessarily the same as that of the $U_i$. Put $X_i=U_i-V_i$, $S_0=0$, $S_n=\sum_{i=1}^n X_i$ for integers $n\ge 1$, and $M_\infty=\sup_{k\ge 0}S_k$ over integer $k$.

Suppose $\mathbb P(X_1=0)<1$. If $S_n\to-\infty$ almost surely, then $M_\infty$ is finite almost surely. If $S_n$ does not tend to $-\infty$ almost surely, then $M_\infty=+\infty$ almost surely. A sufficient condition for almost sure finiteness is $\mathbb E[U_1]<\mathbb E[V_1]$, allowing $\mathbb E[V_1]=+\infty$.

In the separate case $\mathbb P(X_1=0)=1$, the definitions give $S_n=0$ for every $n$ simultaneously almost surely and $M_\infty=0$ almost surely.

## Depends on

- [Running and all-time maxima of a walk](running-and-all-time-walk-maxima.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Equality in distribution](../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Joint law of a finite independent family of random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Measurable functions of disjoint blocks preserve mutual independence](../../foundations/independence-and-zero-one-laws/i-indep-fun-block-functions.md)
- [Random-walk dichotomy](../../random-walks/drift-and-oscillation-of-random-walks/random-walk-dichotomy-zero.md)
- [A random walk is zero exactly when its steps are](../../random-walks/drift-and-oscillation-of-random-walks/zero-walk-iff-ae-forall-eq-zero.md)
- [Monotone convergence theorem with suprema](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Almost sure convergence of averages under pairwise independence](../../laws-of-large-numbers/the-strong-law-for-pairwise-independent-identica/almost-sure-convergence-of-averages-under-pairwi.md)

## Sources

- Onno Boxma, Offer Kella and Michel Mandjes, "On fluctuation-theoretic decompositions via Lindley-type recursions", [arXiv:2212.01811](https://arxiv.org/abs/2212.01811), §3, Proposition 1 for the independent difference inputs; Remark 4, paragraph following (22), for the finite-or-infinite alternative, drift criterion and sufficient mean comparison in the nonzero-input case.
