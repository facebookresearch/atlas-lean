# Gumbel limits for the two end blocks

Let $Y_1,Y_2,\ldots$ be i.i.d. real random variables with mean zero, variance one and finite third absolute moment. Write $T_0=0$ and $T_k=\sum_{i=1}^k Y_i$. For integers $n\ge3$ let $m_n=\lfloor n/\log n\rfloor$ and set

$$
L_n=\max_{1\le j\le m_n}\frac{|T_j|}{\sqrt j},\qquad
R_n=\max_{1\le j\le m_n}\frac{|T_n-T_{n-j}|}{\sqrt j}.
$$

For real $x$, use the threshold

$$
u_n(x)=\frac{2\log\log n+\tfrac12\log\log\log n-\tfrac12\log\pi+x}{\sqrt{2\log\log n}}.
$$

Each of $\mathbb P(L_n\le u_n(x))$ and $\mathbb P(R_n\le u_n(x))$ tends to $\exp(-e^{-x})$ as $n\to\infty$. At this common threshold the two events factor asymptotically:

$$
\mathbb P(L_n\le u_n(x),\ R_n\le u_n(x))
-\mathbb P(L_n\le u_n(x))\,\mathbb P(R_n\le u_n(x))\longrightarrow 0.
$$

## Depends on

- [Independent random variables](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Equality in distribution on possibly different measure spaces](../../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Gumbel CDF](../../../distributions/continuous/the-gumbel-distribution-function-and-its-quantil/gumbel-cdf.md)

## Proof depends on

- [Darling–Erdős limit for absolute partial sums](darling-erdos-absolute-partial-sums.md)
- [Slutsky's theorem (scalar-multiple form)](../../likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/smul-of-tendsto-in-measure-const.md)
- [Measurable functions of disjoint blocks preserve mutual independence](../../../foundations/independence-and-zero-one-laws/i-indep-fun-block-functions.md)

## Sources

- H. Dehling, K. Vuk and M. Wendler, *Change-point detection based on weighted two-sample U-statistics*, Electronic Journal of Statistics 16 (2022), 862–891, [arXiv:2003.12573v3](https://arxiv.org/abs/2003.12573v3), (5), Lemma 5.4 and the proof of Theorem 3, pp. 866, 883–885 (centered i.i.d. case of (15)–(16) with $p=3$ and $\sigma=1$). The two limits use the normalization for $n$, not for $m_n$.
