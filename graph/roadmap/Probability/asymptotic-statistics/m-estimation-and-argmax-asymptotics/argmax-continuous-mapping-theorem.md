# Argmax continuous mapping theorem

Weak convergence of random criterion functions transfers to their maximizers: if the limit criterion has a unique, well-separated maximizer and the near-maximizers of the sample criteria are tight, the near-maximizers converge in distribution to the maximizer of the limit.

**Theorem (argmax continuous mapping).** Let $H$ be a metric space and let $M_n, M : \Omega \times H \to \mathbb{R}$ be stochastic processes such that $M_n \rightsquigarrow M$ in $\ell^\infty(K)$ for every compact $K \subseteq H$ (weak convergence in the sense of Hoffmann-Jørgensen). Suppose that almost every sample path $h \mapsto M(h)$ is upper semicontinuous and has a unique maximizer $\hat h$, a tight random element of $H$, and that for every open $G \ni \hat h$ the separation $M(\hat h) > \sup_{h \notin G,\, h \in K} M(h)$ holds almost surely for each compact $K$. If $\hat h_n$ are $H$-valued maps that are uniformly tight and nearly maximize $M_n$, that is

$$
M_n(\hat h_n) \ge \sup_{h \in H} M_n(h) - o_P(1),
$$

then $\hat h_n \rightsquigarrow \hat h$ in $H$.

## Expansion

Formalizing this node needs outer probability and weak convergence of non-measurable maps in $\ell^\infty(K)$, the portmanteau theorem in that setting, and the notion of uniform tightness. The proof restricts to a compact set carrying most of the mass of $\hat h_n$, uses the continuous mapping theorem for the functional $z \mapsto \sup_{F \cap K} z - \sup_K z$ on closed sets $F$, and concludes by the portmanteau characterization of weak convergence through closed sets. The deterministic consistency version and the concave-criterion special case serve as sanity checks.

## Depends on

- [Wald's argmax theorem for near-maximizers](../../statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/consistency-of-maximum-likelihood/tendsto-of-tendsto-uniformly-on-of-le-ad.md)

## Proof depends on

- [Wald's argmax theorem for near-maximizers](../../statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/consistency-of-maximum-likelihood/tendsto-of-tendsto-uniformly-on-of-le-ad.md)
- [Asymptotic distribution of the maximizer of a random concave criterion](../../nonparametric-survival/survival-regression-and-large-sample-theory/large-sample-theory-of-the-cox-model/part-01/tendsto-in-distribution-argmax.md)

## Sources

- A. W. van der Vaart and J. A. Wellner, "Weak Convergence and Empirical Processes", *Springer*, 1996, Theorem 3.2.2, <https://doi.org/10.1007/978-1-4757-2545-2>.
- J. Kim and D. Pollard, "Cube root asymptotics", *The Annals of Statistics*, 1990, Theorem 2.7, <https://doi.org/10.1214/aos/1176347498>.
