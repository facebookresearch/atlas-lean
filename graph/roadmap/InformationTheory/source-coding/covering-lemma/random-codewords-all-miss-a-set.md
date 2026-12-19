# Probability that independent random codewords all miss a set

If $X$ and the codewords $c_1, \dots, c_M$ are independent and each codeword has law $P_Y$, the probability that $(X, c_j) \notin F$ for every $j$ is the $P_X$-average of the $M$-th power of the probability that one codeword misses the section of $F$ at $X$.

Let $\mathcal X$ and $\mathcal Y$ be standard Borel spaces, let $P_X$ and $P_Y$ be [probability measures](../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathcal X$ and $\mathcal Y$, let $M \ge 1$ be an integer, and let $X, c_1, \dots, c_M$ be [independent](../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md) random elements on a probability space, $X$ of $\mathcal X$ with law $P_X$ and each $c_j$ of $\mathcal Y$ with law $P_Y$. Let $F \subseteq \mathcal X \times \mathcal Y$ be a measurable set, and for $x \in \mathcal X$ let $F_x = \{y \in \mathcal Y : (x, y) \in F\}$ be its section at $x$. Then the function $x \mapsto P_Y(F_x)$ is measurable, and

$$\mathbb P\big[(X, c_j) \notin F \text{ for every } j \in \{1, \dots, M\}\big] = \int_{\mathcal X} \big(1 - P_Y(F_x)\big)^M \, P_X(dx).$$

The page assumes that $\mathcal X$ and $\mathcal Y$ are standard Borel spaces and that $F$ is measurable.

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Sections of a subset of a product](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/set-sections.md)
- [Independence of σ-fields, random variables and events](../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Independent π-systems generate independent σ-algebras, for any index set](../../../Probability/foundations/independent-events-and-random-variables/pi-systems-and-independence/i-indep.md)
- [Uniqueness from measurable rectangles](../../../MeasureTheory/integration/iterated-integrals/product-measure-uniqueness.md)
- [Product measure by vertical sections](../../../MeasureTheory/integration/iterated-integrals/product-measure-vertical.md)
- [Measurability of vertical section measures](../../../MeasureTheory/integration/iterated-integrals/vertical-section-measures.md)
- [Measurability of sections of a set](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/sections-measurable.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 25.1.2, proof of Theorem 25.3, p. 496, and proof of Theorem 25.2, (25.11), pp. 494–495; Frequently used notation, p. 2.
