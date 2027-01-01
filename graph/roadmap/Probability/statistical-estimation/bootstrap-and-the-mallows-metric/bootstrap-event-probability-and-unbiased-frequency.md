# Exact bootstrap event probabilities and unbiased Monte Carlo frequencies

Fix an integer $m\ge 1$ and a list $x=(x_1,\ldots,x_m)$ of elements of an arbitrary set $E$. Entries may repeat. Write $[m]=\{1,\ldots,m\}$ and let $W$ be the set of all maps from $[m]$ to $[m]$. Give the finite index and map spaces the discrete $\sigma$-algebra.

On a probability space let the random variables $J_{b,j}$, indexed by integers $b\ge 0$ and $j\in[m]$, be mutually independent and uniform on $[m]$. The resampling map $W_b$ of replicate $b$ has $W_b(j)=J_{b,j}$.

For $A\subseteq W$ and an integer $B\ge 1$, write

$$
q(A)=\frac{|A|}{m^m},\qquad
\widehat q_B(A)=\frac1B\sum_{b=0}^{B-1}\mathbf 1_{\{W_b\in A\}}.
$$

For every such $A$ and $B$ and every integer $b\ge 0$,

$$
\mathbb P(W_b\in A)=\mathbb E[\widehat q_B(A)]=q(A).
$$

For any $H\subseteq E^m$, take $A=\{w\in W:x\circ w\in H\}$, where $x\circ w=(x_{w(1)},\ldots,x_{w(m)})$. Each map counts separately, even when several maps give the same resampled list. For $m=1$ the frequency equals $q(A)\in\{0,1\}$ for every $B\ge 1$.

## Expansion

Formalize the uniform law of the resampling map and the expectation of the event frequency. Check the preimage count for repeated entries and the single-observation case.

## Depends on

- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Uniform distribution on a finite type](../../distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Partial sums of indicators](../../laws-of-large-numbers/strong-law-of-large-numbers/indicator-sums/partial-sum-indicators.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Joint law of a finite independent family of random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Uniform measure on a finite product](../../distributions/discrete/discrete-uniform-distribution/uniform-measure-on-a-finite-product.md)
- [Probability of an event under the uniform distribution](../../distributions/discrete/discrete-uniform-distribution/to-measure-uniform-fintype-apply.md)
- [Expectation of a sum of indicators](../../laws-of-large-numbers/strong-law-of-large-numbers/indicator-sums/integral-partial-sum-indicators.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)

## Sources

- The fixed-data result is derived here. The linked definitions specify independence and the uniform law on a finite set.
