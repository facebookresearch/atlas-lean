# Reduction of the two CUSUM half-maxima to end blocks

Let $Y_1,Y_2,\ldots$ be i.i.d. real random variables with mean zero, variance one and finite third absolute moment. For $T_k=\sum_{i=1}^k Y_i$ and integers $n\ge3$ write

$$
C_{n,k}=\frac{|T_k-(k/n)T_n|}{\sqrt{k(n-k)/n}}\quad(1\le k<n),\qquad
m_n=\lfloor n/\log n\rfloor,\qquad a_n=\sqrt{2\log\log n}.
$$

The maximum on each half of the sample can be replaced, at the scale $1/a_n$, by a maximum using only the observations nearest that end. Specifically, as $n\to\infty$,

$$
a_n\left(\max_{1\le k\le\lfloor n/2\rfloor} C_{n,k}
-\max_{1\le j\le m_n}\frac{|T_j|}{\sqrt j}\right)\xrightarrow{P}0,
$$

$$
a_n\left(\max_{1\le j\le\lfloor n/2\rfloor} C_{n,n-j}
-\max_{1\le j\le m_n}\frac{|T_n-T_{n-j}|}{\sqrt j}\right)\xrightarrow{P}0.
$$

## Expansion

Separate the approximation on $1\le k\le m_n$ from the bound on $m_n\le k\le\lfloor n/2\rfloor$ that makes this middle range negligible compared with the end block. Treat the other half with the observations in reverse order.

## Depends on

- [Independent random variables](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Equality in distribution on possibly different measure spaces](../../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Convergence in measure in the textbook ε-formulation](../../../convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)

## Proof depends on

- [Donsker's invariance principle](../../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)
- [Strong Brownian approximation with a third moment](strong-brownian-approximation-third-moment.md)
- [Local Brownian law of the iterated logarithm](../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/brownian-iterated-logarithm/iterated-logarithm-right.md)
- [Gumbel limits for the two end blocks](gumbel-limits-for-end-blocks.md)
- [Slutsky's theorem (scalar-multiple form)](../../likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/smul-of-tendsto-in-measure-const.md)

## Sources

- H. Dehling, K. Vuk and M. Wendler, *Change-point detection based on weighted two-sample U-statistics*, Electronic Journal of Statistics 16 (2022), 862–891, [arXiv:2003.12573v3](https://arxiv.org/abs/2003.12573v3), §5.3, Lemmas 5.2–5.6 and the two convergence-in-probability displays in the proof of Theorem 3, pp. 880–884. The sums here are centered, in the i.i.d. case of (15)–(16) with $p=3$ and $\sigma=1$.
