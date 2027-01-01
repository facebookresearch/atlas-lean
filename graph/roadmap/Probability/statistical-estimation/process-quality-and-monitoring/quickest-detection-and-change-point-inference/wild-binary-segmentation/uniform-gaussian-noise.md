# Uniform Gaussian bounds for CUSUMs and interval sums

Let $T\ge2$ be an integer and let $\varepsilon_1,\ldots,\varepsilon_T$ be
independent $N(0,1)$ variables. For integer indices $1\le s\le e\le T$, set

$$
S_{s,e}=\frac{\sum_{t=s}^e\varepsilon_t}{\sqrt{e-s+1}},\qquad
C_{s,e}^b=\sqrt{\frac{e-b}{e-s+1}}\,S_{s,b}
-\sqrt{\frac{b-s+1}{e-s+1}}\,S_{b+1,e}\quad(s\le b<e).
$$

Each fixed $C_{s,e}^b$ and each fixed $S_{s,e}$ has law $N(0,1)$. With natural logarithms,

$$
\begin{aligned}
\mathbb P\!\left(\max_{1\le s\le b<e\le T}|C_{s,e}^b|>\sqrt{8\log T}\right)
&\le 2T^3\exp(-4\log T)=2/T,\\
\mathbb P\!\left(\max_{1\le s\le e\le T}|S_{s,e}|>\sqrt{6\log T}\right)
&\le 2T^2\exp(-3\log T)=2/T.
\end{aligned}
$$

Thus with probability at least $1-4/T$ both maxima are at most their respective thresholds.

## Expansion

Separate the fixed-index Gaussian laws from the simultaneous tail estimates over at most $T^3$ triples and $T^2$ intervals.

## Depends on

- [CUSUM statistic (opposite sign)](../../../../../Biology/cancer-genomics/post-selection-inference-for-changepoints/cusum.md)

## Proof depends on

- [CUSUM and the two-block least-squares fit](cusum-projection.md)
- [One-dimensional marginal of the standard Gaussian](../../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/sheppard-formula/map-inner-std-gaussian.md)
- [Gaussian concentration for linear functions](../../../../concentration-inequalities/gaussian-concentration-for-linear-functions/gaussian-linear-tail.md)

## Sources

- P. Fryzlewicz, *Wild binary segmentation for multiple change-point detection*, Assumption 3.1(i) and Appendix A, (5)–(6), (10) and the event in Lemma A.1, reprint pp. 9 and 24–26, for the noise model, normalization and thresholds. The [arXiv:1411.0858v1 listing](https://arxiv.org/abs/1411.0858v1) records publication in *The Annals of Statistics* 42 (2014), 2243–2281 (listing read 2026-12-22). The result with these explicit two-sided failure bounds is derived here.
