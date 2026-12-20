# Breiman's lemma and the single-big-jump principle for regularly varying sums

Regular variation of tail index $-\alpha$ ($\alpha > 0$) is preserved under multiplication by an independent factor with a finite $(\alpha + \delta)$-th moment and under positive linear combinations of independent terms, whose large exceedance is dominated by a single summand.

Let $\alpha > 0$ and let $\bar{F} : (0, \infty) \to [0, 1]$ be regularly varying of index $-\alpha$, so $\bar{F}(t) = t^{-\alpha} L(t)$ with $L$ slowly varying.

1. **Breiman's lemma.** Let $Z \ge 0$ and $W \ge 0$ be independent random variables such that $\mathbb{P}(Z > t) \sim \bar{F}(t)$ as $t \to \infty$ and $\mathbb{E}[W^{\alpha + \delta}] < \infty$ for some $\delta > 0$. Then

$$
\lim_{t \to \infty} \frac{\mathbb{P}(W Z > t)}{\mathbb{P}(Z > t)} = \mathbb{E}[W^\alpha].
$$

2. **Single-big-jump principle for weighted independent sums.** Let $Z_1, \dots, Z_m$ ($m \ge 1$) be mutually independent real random variables satisfying $\mathbb{P}(Z_j > t) \sim c_j\, \bar{F}(t)$ with $c_j > 0$ and $\mathbb{P}(Z_j < -t) = o(\bar{F}(t))$ as $t \to \infty$ for every $j \in \{1, \dots, m\}$. For any strictly positive weights $a_1, \dots, a_m > 0$,

$$
\lim_{t \to \infty} \frac{\mathbb{P}\!\left(\sum_{j=1}^m a_j Z_j > t\right)}{\bar{F}(t)} = \sum_{j=1}^m c_j a_j^\alpha.
$$

Moreover, for every $\eta \in (0, 1)$ and each $k \in \{1, \dots, m\}$,

$$
\lim_{t \to \infty} \mathbb{P}\!\left(a_k Z_k > (1 - \eta) t,\; \max_{j \ne k} a_j Z_j \le \eta t \;\middle|\; \sum_{j=1}^m a_j Z_j > t\right) = \frac{c_k a_k^\alpha}{\sum_{j=1}^m c_j a_j^\alpha}.
$$

The denominator $\sum_{j=1}^m c_j a_j^\alpha$ is strictly positive because $c_j > 0$ and $a_j > 0$. In Breiman's lemma the extra $\delta > 0$ moment margin ensures uniform integrability via Potter's bound.

## Depends on

- [Regularly varying function](../regular-variation/is-regularly-varying.md)
- [Right tail of a measure](../regular-variation/right-tail.md)
- [Independence of sigma-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Regularly varying function](../regular-variation/is-regularly-varying.md)
- [Potter's bound](../regular-variation/potter-upper.md)
- [Right tail of a measure](../regular-variation/right-tail.md)
- [Independence of sigma-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Sources

- L. Breiman, *On some limit theorems similar to the arc-sin law*, Theory of Probability and its Applications 10 (1965), 323–331, [DOI:10.1137/1110037](https://doi.org/10.1137/1110037), Proposition 3.
- P. Embrechts, C. Klüppelberg, and T. Mikosch, *Modelling Extremal Events for Insurance and Finance*, Springer (1997), [DOI:10.1007/978-3-642-33483-2](https://doi.org/10.1007/978-3-642-33483-2), Lemma 1.3.1 and Proposition A3.8.
- S. I. Resnick, *Heavy-Tail Phenomena: Probabilistic and Statistical Modeling*, Springer (2007), [DOI:10.1007/978-0-387-45024-7](https://doi.org/10.1007/978-0-387-45024-7), Chapter 7, Proposition 7.5.
