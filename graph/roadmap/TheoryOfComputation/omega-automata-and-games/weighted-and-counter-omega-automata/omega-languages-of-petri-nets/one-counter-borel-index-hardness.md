# Borel index-set hardness for one-counter ω-languages

Let $(\mathcal A_z)_{z\in\mathbb N}$ be the effective enumeration of nondeterministic real-time Büchi one-counter automata with a zero test over the fixed alphabet of Finkel's one-counter index problems. Fix a positive countable ordinal $\alpha$ and let $\mathcal C$ be any one of the following families of subsets of the infinite-word space: $\boldsymbol\Sigma^0_\alpha$, $\boldsymbol\Pi^0_\alpha$, or all Borel sets. Then

$$
\{z\in\mathbb N:L(\mathcal A_z)\in\mathcal C\}
$$

is $\Pi^1_2$-hard under total computable injective reductions.

## Proof idea

Finkel uses the same reduction for all three families. In the universal case the resulting language is the entire space, which is clopen and belongs to every positive Borel level. In the other case it is not Borel.

## Depends on

- [Real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md)
- [Borel classes of infinite words](borel-classes-of-infinite-words.md)
- [Analytical hierarchy and computable injective reductions](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Universality reduction behind the one-counter Borel bounds](one-counter-borel-reduction-inputs.md)

## Sources

- O. Finkel, “Highly Undecidable Problems for Infinite Computations,” *RAIRO – Theoretical Informatics and Applications* 43(2), 339–364 (2009), [journal](https://doi.org/10.1051/ita/2009001), [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1), Theorem 3.23 and its proof.
- O. Finkel and M. Skrzypczak, “On the Expressive Power of Non-deterministic and Unambiguous Petri Nets over Infinite Words,” *Fundamenta Informaticae* 183(3–4), 243–291 (2021), [journal](https://doi.org/10.3233/FI-2021-2088), [arXiv:2107.04025v2](https://arxiv.org/abs/2107.04025v2), Theorem 5.1.
