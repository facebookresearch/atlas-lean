# Gumbel limit of normalized exponential maxima

Let $X_1,X_2,\ldots$ be mutually independent exponential random variables of the same rate $\lambda>0$. For $n\ge1$ put $M_n=\max_{1\le i\le n}X_i$. Center by $(\log n)/\lambda$ and scale by $1/\lambda$. For every fixed real $x$,

$$
\lim_{n\to\infty}\Pr(\lambda M_n-\log n\le x)=\exp(-e^{-x}).
$$

## Worked capstone: the exact finite law

At finite $n$ the argument of the exponential CDF can be negative. On the observation scale $X_i\ge0$ almost surely and $\Pr(X_i>t)=e^{-\lambda t}$ for $t\ge0$. Applying the exact IID maximum identity with those two branches gives

$$
\Pr(\lambda M_n-\log n\le x)=
\begin{cases}
0,& x<-\log n,\\
(1-e^{-x}/n)^n,&x\ge-\log n.
\end{cases}
$$

For the rate-one case, solve $n\Pr(X_i>b_n)=ne^{-b_n}=1$: $b_n=\log n$. For general rate, the cutoff on the observation scale is $(x+\log n)/\lambda$. It is negative in the first branch. Otherwise the one-observation CDF there is $1-e^{-x}/n$, and independence gives the power. At the shared boundary this power is zero. Extending it *below* the boundary is wrong: for $n=2$, $x=-\log 4$, the power would be one although the event is impossible.

Fix $x$. Eventually $n>e^{-x}$ and the expected number of exceedances at this cutoff equals $e^{-x}$. The [moving-cutoff criterion](maxima-tail-criterion.md) gives the limit $\exp(-e^{-x})$, the [standard Gumbel CDF](../../continuous/the-gumbel-distribution-function-and-its-quantil/gumbel-cdf.md). Equivalently apply $(1+t/n)^n\to e^t$ with $t=-e^{-x}$. At $x=0$, $n=2$ gives $1/4$, versus $e^{-1}\approx0.367879$ in the limit. The [slowest-first-passage theorem](../../../../Biology/systems-biology/stochastic-biochemical-dynamics/slowest-first-passage-times/gumbel-type-limit-of-the-slowest-first-passage-times.md) also gives this limit at $k=p=0$, $A=1$; the finite-sample calculation does not need that theorem.

## Depends on

- [Mutual independence of random variables](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Exponential CDF for a positive rate](../../continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-real-le-of-has-law-exp-measure.md)
- [Standard Gumbel CDF](../../continuous/the-gumbel-distribution-function-and-its-quantil/gumbel-cdf.md)

## Proof depends on

- [Moving-cutoff tail criterion](maxima-tail-criterion.md)
- [Exact IID maximum law](iid-maximum.md)
- [Exponential CDF for a positive rate](../../continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-real-le-of-has-law-exp-measure.md)

## Sources

- [QRM Tutorial, *Extreme value theory*, §5.1.1, Example 5.4 (rate and normalization)](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=8)
- [Richard A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg (2008), slide 7, example 2 (unit rate)](https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=4)
