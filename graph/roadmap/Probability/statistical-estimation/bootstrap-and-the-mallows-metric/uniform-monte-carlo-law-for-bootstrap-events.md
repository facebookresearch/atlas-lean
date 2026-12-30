# Uniform Monte Carlo convergence over bootstrap events for fixed data

Fix an integer $m\ge1$, write $[m]=\{1,\ldots,m\}$ and let $W$ be the set of maps $[m]\to[m]$. Fix a data list $x=(x_1,\ldots,x_m)$ in an arbitrary set $E$, allowing repeated entries. For $w\in W$, write $x\circ w=(x_{w(1)},\ldots,x_{w(m)})$.

On a probability space let $J_{b,j}$, for integers $b\ge0$ and $j\in[m]$, be mutually independent random variables uniform on $[m]$. Give all finite index and map spaces the discrete $\sigma$-algebra. The resampling map of replicate $b$ is $W_b(j)=J_{b,j}$.

For an event $A\subseteq W$ and an integer $B\ge1$, define

$$
q(A)=\frac{|A|}{m^m},\qquad
\widehat q_B(A)=\frac1B\sum_{b=0}^{B-1}\mathbf 1_{\{W_b\in A\}}.
$$

For every $A$ and all such $b,B$,

$$
\mathbb P(W_b\in A)=\mathbb E[\widehat q_B(A)]=q(A).
$$

Moreover, with probability one,

$$
\lim_{B\to\infty}\max_{A\subseteq W}\bigl|\widehat q_B(A)-q(A)\bigr|=0.
$$

For an event $H\subseteq E^m$ on resampled lists, the corresponding event is $A=\{w\in W:x\circ w\in H\}$. The count is of maps, not of distinct resampled lists. For $m=1$ the frequency equals $q(A)\in\{0,1\}$ for every $B\ge1$.

## Depends on

- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Uniform distribution on a finite type](../../distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)

## Proof depends on

- [Independent tuples on disjoint index sets](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independent-tuples-on-disjoint-index-sets.md)
- [Probability of an event under the uniform distribution](../../distributions/discrete/discrete-uniform-distribution/to-measure-uniform-fintype-apply.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Strong law of large numbers](../../distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)

## Sources

- The fixed-data result is derived here. The linked definitions specify independence and the uniform law on a finite set.
