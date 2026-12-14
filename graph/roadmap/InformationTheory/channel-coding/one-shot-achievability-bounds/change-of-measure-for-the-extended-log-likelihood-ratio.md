# Change of measure for the extended log-likelihood ratio

An expectation under $Q$, restricted to where the extended log-likelihood ratio $T$ of $P$ against $Q$ exceeds $-\infty$, equals the expectation under $P$ weighted by $\exp(-T)$, and symmetrically with $P$ and $Q$ exchanged.

Let $\mathcal X$ be a measurable space and let $P$ and $Q$ be [probability measures](../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathcal X$. Let $\mu$ be a σ-finite measure on $\mathcal X$ with $P \ll \mu$ and $Q \ll \mu$, such as $\mu = P + Q$, and let $p$ and $q$ be Radon–Nikodym derivatives of $P$ and $Q$ with respect to $\mu$: measurable functions $\mathcal X \to [0, \infty)$ with $P(E) = \int_E p \, d\mu$ and $Q(E) = \int_E q \, d\mu$ for every measurable set $E \subseteq \mathcal X$. Fix a base $b > 1$, and write $\log$ for the logarithm to base $b$ and $\exp(t) = b^t$, with $\exp(-\infty) = 0$ and $\exp(+\infty) = +\infty$. The extended log-likelihood ratio of $P$ against $Q$, for these choices of $\mu$, $p$ and $q$, is the function $T : \mathcal X \to [-\infty, +\infty]$ given by

$$T(x) = \begin{cases} \log \dfrac{p(x)}{q(x)}, & p(x) > 0 \text{ and } q(x) > 0, \\ +\infty, & p(x) > 0 \text{ and } q(x) = 0, \\ -\infty, & p(x) = 0 \text{ and } q(x) > 0, \\ 0, & p(x) = q(x) = 0. \end{cases}$$

Then for every measurable function $h : \mathcal X \to [0, +\infty]$,

$$\mathbb E_Q\big[h \, 1\{T > -\infty\}\big] = \mathbb E_P\big[h \exp(-T)\big] \qquad \text{and} \qquad \mathbb E_P\big[h \, 1\{T < +\infty\}\big] = \mathbb E_Q\big[h \exp(T)\big],$$

where $\mathbb E_P$ and $\mathbb E_Q$ are the integrals against $P$ and $Q$ of functions with values in $[0, +\infty]$, and products in $[0, +\infty]$ take $0 \cdot (+\infty) = 0$.

The page assumes that $\mu$ is σ-finite and that $h$ is measurable with values in $[0, +\infty]$.

## Remarks

The source, paraphrased: for probability measures $P$ and $Q$ with densities $p$ and $q$ with respect to a dominating measure $\mu$, such as $\mu = P + Q$, the extended log-likelihood ratio is $T = \operatorname{Log} \frac{p}{q}$, given by the four cases above (Definition 14.4, p. 280 of the copy read, with the function $\operatorname{Log}$ of (2.10), p. 25); and for any function $h : \mathcal X \to \mathbb R$, $\mathbb E_Q[h(X) 1\{T > -\infty\}] = \mathbb E_P[h(X) \exp(-T)]$ and $\mathbb E_P[h(X) 1\{T < +\infty\}] = \mathbb E_Q[h(X) \exp(T)]$ (Theorem 14.6, part 1, (14.5) and (14.6), p. 281). Its proof first observes that $Q[T = +\infty] = P[T = -\infty] = 0$, (14.8), then writes both sides of (14.5) as integrals against $\mu$ of $q h$ and of $p \exp(-T) h$ over the set where $T$ is finite, which agree because $\exp(-T) = q / p$ there and $\exp(-T) = 0$ where $T = +\infty$, and obtains (14.6) by exchanging $P$ and $Q$ (pp. 281–282). Logarithms and exponentials are to a generic common base (Frequently used notation, p. 1). The source does not say that $\mu$ is σ-finite and does not restrict $h$; the page adds the assumptions that $\mu$ is σ-finite, under which the densities exist, and that $h$ is measurable with values in $[0, +\infty]$.

The source's claims beyond the statement above, paraphrased with their locators: when $P \ll Q$, $T = \log \frac{dP}{dQ}$ almost everywhere for $P$ and $Q$ (p. 281); and part 2 of the theorem bounds $\mathbb E_Q[f(X) 1\{T \ge \tau\}]$ by $\mathbb E_P[f(X) 1\{T \ge \tau\}] \exp(-\tau)$ for $f \ge 0$ and real $\tau$, (14.7) (p. 281).

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Integrating against a Radon–Nikodym derivative](../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 14.2, Definition 14.4, p. 280, and Theorem 14.6, part 1, (14.5) and (14.6), with its proof, pp. 281–282; the function $\operatorname{Log}$, (2.10), p. 25; notation, p. 1.
