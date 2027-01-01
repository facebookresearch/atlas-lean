# Uniform almost sure convergence of bootstrap event frequencies for fixed data

Fix an integer $m\ge 1$. Let $[m]=\{1,\ldots,m\}$ and let $W$ consist of all maps from $[m]$ to $[m]$. Give the finite index and map spaces the discrete $\sigma$-algebra. On a probability space take mutually independent random variables $J_{b,j}$, uniform on $[m]$, for integers $b\ge 0$ and $j\in[m]$. Put $W_b(j)=J_{b,j}$.

For every $A\subseteq W$, let $q(A)=|A|/m^m$. For each integer $B\ge 1$ define the Monte Carlo frequency

$$
\widehat q_B(A)=\frac1B\sum_{b=0}^{B-1}\mathbf 1_{\{W_b\in A\}}.
$$

With probability one over the resampling draws, as the number of replicates grows with $m$ fixed,

$$
\lim_{B\to\infty}\max_{A\subseteq W}\bigl|\widehat q_B(A)-q(A)\bigr|=0.
$$

In particular, fix a list $x=(x_1,\ldots,x_m)$ in an arbitrary set $E$, allowing repeated entries. The same probability-one event works for every $H\subseteq E^m$ by taking $A=\{w\in W:(x_{w(1)},\ldots,x_{w(m)})\in H\}$. The maximum discrepancy is zero for every $B\ge 1$ when $m=1$.

## Expansion

Formalize the strong law for each event indicator and the passage to a single probability-one event for the maximum over all subsets of $W$. Include the empty event, the full event and the case $m=1$.

## Depends on

- [Exact bootstrap event probabilities and unbiased Monte Carlo frequencies](bootstrap-event-probability-and-unbiased-frequency.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Uniform distribution on a finite type](../../distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Partial sums of indicators](../../laws-of-large-numbers/strong-law-of-large-numbers/indicator-sums/partial-sum-indicators.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Independent tuples on disjoint index sets](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independent-tuples-on-disjoint-index-sets.md)
- [Independent events have independent indicators](../../laws-of-large-numbers/strong-law-of-large-numbers/indicator-sums/indep-fun-indicator-of-indep-set.md)
- [Strong law of large numbers](../../distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)

## Sources

- The fixed-data result is derived here. The linked definitions specify independence and the uniform law on a finite set.
