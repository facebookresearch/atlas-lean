# Darling–Erdős limit for absolute partial sums

Let $Y_1,Y_2,\ldots$ be i.i.d. real random variables with mean zero, variance one and $\mathbb E|Y_1|^3<\infty$. Write $T_k=\sum_{i=1}^k Y_i$. For integers $n\ge3$ put

$$
a_n=\sqrt{2\log\log n},\qquad
b_n=2\log\log n+\tfrac12\log\log\log n-\tfrac12\log\pi.
$$

Then for every real $x$,

$$
\lim_{n\to\infty}\mathbb P\!\left(
 a_n\max_{1\le k\le n}\frac{|T_k|}{\sqrt k}-b_n\le x
\right)=\exp(-e^{-x}).
$$

## Expansion

Establish the limit for $T_k=W(k)$ at integer times of a standard Brownian motion. For the transfer to general sums, separate the negligible initial range from the range where the strong approximation controls the maximum after multiplication by $a_n$.

## Depends on

- [Independent random variables](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Equality in distribution on possibly different measure spaces](../../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Gumbel CDF](../../../distributions/continuous/the-gumbel-distribution-function-and-its-quantil/gumbel-cdf.md)

## Proof depends on

- [Strong Brownian approximation with a third moment](strong-brownian-approximation-third-moment.md)
- [Law of the iterated logarithm, square-integrable form](../../../laws-of-large-numbers/law-of-the-iterated-logarithm/law-of-the-iterated-logarithm-of-mem-lp.md)

## Sources

- H. Dehling, K. Vuk and M. Wendler, *Change-point detection based on weighted two-sample U-statistics*, Electronic Journal of Statistics 16 (2022), 862–891, [arXiv:2003.12573v3](https://arxiv.org/abs/2003.12573v3), Definitions 2.1–2.2, (5), (15)–(17), Theorem 4 and §5.4, pp. 865–866, 869, 885–887. This is the centered i.i.d. case with $p=3$ and $\sigma=1$. The printed theorem omits centering; the Brownian approximation on p. 887 requires it. The PDF carries the journal citation on p. 862.
