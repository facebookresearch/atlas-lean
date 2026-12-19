# Poisson and fixed-count bounds for tagged empirical fields

Let $\Lambda\subset\mathbb R^d$ be compact with $C^1$ boundary and nonempty interior, and write $v=|\Lambda|$ for its Lebesgue measure. For a locally finite point configuration $C$, define the tagged field

$$
F_N(C)=\frac1v\int_\Lambda\delta_{(x,\theta_{N^{1/d}x}C)}\,dx,
$$

where $\theta_y$ translates by $-y$. The configuration space has the vague topology and the space of probability laws on $\Lambda\times\operatorname{Config}$ has the weak topology. A stationary tagged law $\bar P$ has first marginal $dx/v$ and translation-invariant conditional laws $\bar P^x$ for almost every tag. Write $e(\bar P)=\int_\Lambda\operatorname{ent}[\bar P^x\mid\Pi^1]dx$, the tagged specific relative entropy with respect to the unit-intensity Poisson law $\Pi^1$.

If $C$ has law $\Pi^1$ on all of $\mathbb R^d$, then the laws of $F_N(C)$ satisfy a large deviation principle at speed $N$ with rate $e$ on stationary tagged laws (Lemma 7.7).

Instead sample $C$ from the law of exactly $N$ independent uniform points in $N^{1/d}\Lambda$, with no points outside. Denote the resulting law of $F_N(C)$ by $S_N$. For any stationary tagged target $\bar P$, the small-ball upper exponent is bounded by

$$
\lim_{\delta\downarrow0}\limsup_{N\to\infty}N^{-1}\log S_N(B(\bar P,\delta))
\le-e(\bar P)-(\log v-v+1).
$$

The corresponding lower bound with $\liminf$ holds if $\int_\Lambda\mathbb E_{\bar P^x}[C(Q_1)]\,dx=1$, where $Q_1$ is the unit cube and $C(Q_1)$ counts its points. This is an integrated intensity constraint against unnormalized Lebesgue measure, not unit intensity at every tag. Balls are in the weak topology, and $\log 0=-\infty$.

## Depends on

- [Large deviation principle at speed $a_N$](../../../large-deviations/large-deviation-principle/satisfies-ldpat-speed.md)
- [Tagged empirical field and specific relative entropy of point processes](tagged-empirical-field-and-specific-relative-entropy.md)

## Proof depends on

- [Tagged empirical field and specific relative entropy of point processes](tagged-empirical-field-and-specific-relative-entropy.md)

## Sources

- T. Leblé and S. Serfaty, *Large deviation principle for empirical fields of log and Riesz gases*, Invent. Math. **210** (2017), 645–757, [DOI 10.1007/s00222-017-0738-0](https://doi.org/10.1007/s00222-017-0738-0), read in the [authors’ final version, arXiv:1502.02970v3](https://arxiv.org/pdf/1502.02970v3), §2.6.3 (p. 16), §2.8, and §§7.2.1–7.2.3, Proposition 7.5, Lemmas 7.6–7.8 and equations (7.11)–(7.13) (pp. 62–67).
