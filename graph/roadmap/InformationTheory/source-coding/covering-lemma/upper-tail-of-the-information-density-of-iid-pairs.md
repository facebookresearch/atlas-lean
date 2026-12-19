# Upper tail of the information density of i.i.d. pairs

For i.i.d. pairs with finite mutual information, the information density of the first $n$ pairs exceeds $n(I(A; B) + \delta)$ with probability tending to $0$, for every $\delta > 0$.

Let $\mathcal A$ and $\mathcal B$ be standard Borel spaces, let $P_{A,B}$ be a [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathcal A \times \mathcal B$ whose [mutual information](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md) $I(A; B)$, in bits, is finite, and let $(A_1, B_1), (A_2, B_2), \dots$ be [independent](../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md) random pairs on a probability space, each with law $P_{A,B}$. For each integer $n \ge 1$ write $A^n = (A_1, \dots, A_n)$ and $B^n = (B_1, \dots, B_n)$, and let $i_n$ be an [information density](../../channel-coding/one-shot-achievability-bounds/information-density.md) of the law of $(A^n, B^n)$ on $\mathcal A^n \times \mathcal B^n$, with logarithms to base 2. Then for every real number $\delta > 0$,

$$\mathbb P\big[i_n(A^n; B^n) > n(I(A; B) + \delta)\big] \to 0 \quad (n \to \infty).$$

The page assumes that $\mathcal A$ and $\mathcal B$ are standard Borel spaces and that $I(A; B)$ is finite.

## Expansion

This page states a precise result. A good expansion adds a page for each of the following prerequisites and links it under the dependency sections below:

- Proof prerequisite: the information density of the law of $(A^n, B^n)$ is almost surely the sum $\sum_{j=1}^n i(A_j; B_j)$ of the information densities of the pairs, which are i.i.d. with mean $I(A; B)$ (proof of Theorem 19.8, p. 376 of the copy read). Lead, for the additivity of the expectations: the Mathlib-credited page [Chain rule for the relative entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div-comp-prod-eq-add.md).
- Proof prerequisite: the expectation of the information density is well defined, nonnegative and equal to the mutual information (Proposition 18.2, p. 351), with the identity (2.12) of Lemma 2.5, p. 25, on which its proof rests. Lead: Mathlib's `InformationTheory.toReal_klDiv` (pinned revision, `Mathlib/InformationTheory/KullbackLeibler/Basic.lean`, line 151), which has no page: for $\mu \ll \nu$ with an integrable log-likelihood ratio, the Kullback–Leibler divergence is the integral of that ratio plus $\nu(\mathcal X) - \mu(\mathcal X)$.
- Proof prerequisite: the weak law of large numbers for i.i.d. integrable real random variables. Leads: the [strong law of large numbers](../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md), and Mathlib's `MeasureTheory.tendstoInMeasure_of_tendsto_ae`; for finite alphabets, the [law of large numbers for information density](../../channel-coding/law-of-large-numbers-for-information-density.md).

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Mutual information of a joint probability measure](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Information density](../../channel-coding/one-shot-achievability-bounds/information-density.md)
- [Independence of σ-fields, random variables and events](../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 25.1.2, proof of Theorem 25.1, p. 496; Section 19.2, proof of Theorem 19.8, p. 376; Section 18.1, Definition 18.1 and Proposition 18.2, p. 351; Section 2.2, Lemma 2.5, p. 25; Frequently used notation, p. 2.
