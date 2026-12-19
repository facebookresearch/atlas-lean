# Change of measure for the information density

An expectation under the product $P_X P_Y$ of the marginals, restricted to where the information density exceeds $-\infty$, equals an expectation under the joint law $P_{X,Y}$ weighted by $\exp(-i)$.

Let $\mathcal X$ and $\mathcal Y$ be measurable spaces, let $P_{X,Y}$ be a probability measure on $\mathcal X \times \mathcal Y$ with marginals $P_X$ and $P_Y$, and let $\mu$ be a σ-finite measure on $\mathcal X \times \mathcal Y$ with $P_{X,Y} \ll \mu$ and $P_X P_Y \ll \mu$, where $P_X P_Y$ is the product of the marginals of $P_{X,Y}$ (every set of $\mu$-measure $0$ has measure $0$ under both), and let $i$ be the [information density](information-density.md) of $P_{X,Y}$ with respect to $\mu$, with $\log$ and $\exp$ to its base $b > 1$. Let $(X, Y)$ be a random pair with law $P_{X,Y}$, and let $\bar X$ be a random element of $\mathcal X$ with law $P_X$, independent of $(X, Y)$. Then for every measurable function $g : \mathcal X \times \mathcal Y \to [0, +\infty]$,

$$\mathbb E\big[g(\bar X, Y) \, 1\{i(\bar X; Y) > -\infty\}\big] = \mathbb E\big[g(X, Y) \exp(-i(X; Y))\big],$$

where $\exp(-(+\infty)) = 0$, $\exp(-(-\infty)) = +\infty$, products in $[0, +\infty]$ take $0 \cdot (+\infty) = 0$, and both sides lie in $[0, +\infty]$.

The page assumes that $g$ is measurable with values in $[0, +\infty]$.

## Depends on

- [Information density](information-density.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [σ-finite measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)

## Proof depends on

- [Change of measure for the extended log-likelihood ratio](change-of-measure-for-the-extended-log-likelihood-ratio.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 18.1, Proposition 18.3, part 1, (18.3), p. 352; Section 14.2, Definition 14.4, p. 280, and Theorem 14.6, (14.5), with its proof, pp. 281–282.
