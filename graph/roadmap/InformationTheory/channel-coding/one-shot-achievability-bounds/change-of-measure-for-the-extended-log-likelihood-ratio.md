# Change of measure for the extended log-likelihood ratio

An expectation under $Q$, restricted to where the extended log-likelihood ratio $T$ of $P$ against $Q$ exceeds $-\infty$, equals the expectation under $P$ weighted by $\exp(-T)$, and symmetrically with $P$ and $Q$ exchanged.

Let $\mathcal X$ be a measurable space and let $P$ and $Q$ be [probability measures](../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathcal X$. Let $\mu$ be a σ-finite measure on $\mathcal X$ with $P \ll \mu$ and $Q \ll \mu$, such as $\mu = P + Q$, and let $p$ and $q$ be Radon–Nikodym derivatives of $P$ and $Q$ with respect to $\mu$: measurable functions $\mathcal X \to [0, \infty)$ with $P(E) = \int_E p \, d\mu$ and $Q(E) = \int_E q \, d\mu$ for every measurable set $E \subseteq \mathcal X$. Fix a base $b > 1$, and write $\log$ for the logarithm to base $b$ and $\exp(t) = b^t$, with $\exp(-\infty) = 0$ and $\exp(+\infty) = +\infty$. The extended log-likelihood ratio of $P$ against $Q$, for these choices of $\mu$, $p$ and $q$, is the function $T : \mathcal X \to [-\infty, +\infty]$ given by

$$T(x) = \begin{cases} \log \dfrac{p(x)}{q(x)}, & p(x) > 0 \text{ and } q(x) > 0, \\ +\infty, & p(x) > 0 \text{ and } q(x) = 0, \\ -\infty, & p(x) = 0 \text{ and } q(x) > 0, \\ 0, & p(x) = q(x) = 0. \end{cases}$$

Then for every measurable function $h : \mathcal X \to [0, +\infty]$,

$$\mathbb E_Q\big[h \, 1\{T > -\infty\}\big] = \mathbb E_P\big[h \exp(-T)\big] \qquad \text{and} \qquad \mathbb E_P\big[h \, 1\{T < +\infty\}\big] = \mathbb E_Q\big[h \exp(T)\big],$$

where $\mathbb E_P$ and $\mathbb E_Q$ are the integrals against $P$ and $Q$ of functions with values in $[0, +\infty]$, and products in $[0, +\infty]$ take $0 \cdot (+\infty) = 0$.

The page assumes that $\mu$ is σ-finite and that $h$ is measurable with values in $[0, +\infty]$.

## Remarks

The source's claims beyond the statement above. The source observes that when $P \ll Q$ the function $T$ agrees with $\log \frac{dP}{dQ}$ at $P$-almost every and at $Q$-almost every point (Section 14.2, p. 281 of the copy read).

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [σ-finite measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)

## Proof depends on

- [Integrating against a measure with a density](../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 14.2, Definition 14.4, p. 280, and Theorem 14.6, part 1, (14.5) and (14.6), with its proof, pp. 281–282; the function $\operatorname{Log}$, (2.10), p. 25; notation, p. 1.
