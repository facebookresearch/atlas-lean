# One-shot bound on the probability that no random codeword covers

If $M$ codewords are drawn independently from the output law $P_Y$, independently of $X$, the probability that no codeword $c$ satisfies $(X, c) \in F$ is at most $e^{-M/\gamma}$ plus the probability, under the joint law, that a pair lies outside $F$ or has information density above $\log \gamma$.

Let $\mathcal X$ and $\mathcal Y$ be standard Borel spaces, let $P_X$ be a [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathcal X$ and let $P_{Y \mid X}$ be a Markov kernel from $\mathcal X$ to $\mathcal Y$. Let $P_{X,Y}$ be the joint law on $\mathcal X \times \mathcal Y$, the probability measure with $P_{X,Y}(E) = \int_{\mathcal X} P_{Y \mid X}(E_x \mid x) \, P_X(dx)$ for every measurable set $E \subseteq \mathcal X \times \mathcal Y$, where $E_x = \{y \in \mathcal Y : (x, y) \in E\}$, let $P_Y$ be its marginal on $\mathcal Y$, and let $i$ be an [information density](../../channel-coding/one-shot-achievability-bounds/information-density.md) of $P_{X,Y}$, with $\log$ to its base $b > 1$. Let $M \ge 1$ be an integer and let $X, c_1, \dots, c_M$ be [independent](../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md) random elements on a probability space, $X$ of $\mathcal X$ with law $P_X$ and each $c_j$ of $\mathcal Y$ with law $P_Y$. Then for every measurable set $F \subseteq \mathcal X \times \mathcal Y$ and every real number $\gamma > 0$,

$$\mathbb P\big[(X, c_j) \notin F \text{ for every } j \in \{1, \dots, M\}\big] \le e^{-M/\gamma} + P_{X,Y}\big(\{(x, y) \in \mathcal X \times \mathcal Y : (x, y) \notin F \text{ or } i(x; y) > \log \gamma\}\big),$$

where $e$ is the base of the natural logarithm.

The page assumes that $\mathcal X$ and $\mathcal Y$ are standard Borel spaces and that $F$ is measurable.

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Sections of a subset of a product](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/set-sections.md)
- [Information density](../../channel-coding/one-shot-achievability-bounds/information-density.md)
- [Independence of σ-fields, random variables and events](../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Probability that independent random codewords all miss a set](random-codewords-all-miss-a-set.md)
- [Exponential bound on a power of one minus a probability](exponential-bound-on-a-power-of-one-minus-a-probability.md)
- [Conditional change of measure for the information density](../../channel-coding/one-shot-achievability-bounds/conditional-change-of-measure-for-the-information-density.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 25.2, proof of Theorem 25.5, p. 499; Section 25.1.2, Theorem 25.3 and its proof, p. 496, and the proof of Theorem 25.2, (25.11)–(25.14), pp. 494–495; Section 18.1, Definition 18.1, p. 351, and Proposition 18.3, (18.4), p. 352; Frequently used notation, p. 2.
