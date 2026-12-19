# Covering lemma

For a joint law $P_{A,B}$ and a rate $R > I(A; B)$, a random codebook of $\lceil 2^{nR} \rceil$ codewords drawn independently from $P_B^{\otimes n}$ contains a codeword $c$ with $(A^n, c) \in F$ with probability at least that of $(A^n, B^n) \in F$, up to a term that vanishes uniformly in the set $F$.

Let $\mathcal A$ and $\mathcal B$ be standard Borel spaces, let $P_{A,B}$ be a [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathcal A \times \mathcal B$ with marginal $P_B$ on $\mathcal B$, and let $I(A; B)$ be the [mutual information](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md) of $P_{A,B}$, in bits. Let $(A_1, B_1), (A_2, B_2), \dots$ be [independent](../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md) random pairs on a probability space, each with law $P_{A,B}$, and write $A^n = (A_1, \dots, A_n)$ and $B^n = (B_1, \dots, B_n)$. Let $R$ be a real number with $R > I(A; B)$. For each integer $n \ge 1$ let $M_n = \lceil 2^{nR} \rceil$, and let $c_1, \dots, c_{M_n}$ be random elements of $\mathcal B^n$, each with law $P_B^{\otimes n}$, the $n$-fold product of $P_B$, such that $c_1, \dots, c_{M_n}$ and the sequence $((A_j, B_j))_{j \ge 1}$ are independent. Then there are real numbers $\varepsilon_1, \varepsilon_2, \dots$, depending only on $P_{A,B}$ and $R$, with $\varepsilon_n \to 0$ as $n \to \infty$, such that for every $n \ge 1$ and every measurable set $F \subseteq \mathcal A^n \times \mathcal B^n$,

$$\mathbb P\big[(A^n, c_m) \in F \text{ for some } m \in \{1, \dots, M_n\}\big] \ge \mathbb P\big[(A^n, B^n) \in F\big] - \varepsilon_n.$$

The page assumes that $\mathcal A$ and $\mathcal B$ are standard Borel spaces, that the codebook is independent of the pairs $(A_j, B_j)$, that the codebook has $M_n = \lceil 2^{nR} \rceil$ codewords, and that $F$ is measurable.

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Mutual information of a joint probability measure](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Independence of σ-fields, random variables and events](../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [One-shot bound on the probability that no random codeword covers](no-random-codeword-covers.md)
- [Upper tail of the information density of i.i.d. pairs](upper-tail-of-the-information-density-of-iid-pairs.md)
- [Joint law of a finite independent family of random variables](../../../Probability/foundations/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Disintegration of a joint law by the conditional distribution](../../../Probability/foundations/regular-conditional-distributions/comp-prod-map-cond-distrib.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 25.2, Theorem 25.5, (25.16), p. 498, and its proof, p. 499; proof of Theorem 25.2, p. 494; Frequently used notation, pp. 1–2.
