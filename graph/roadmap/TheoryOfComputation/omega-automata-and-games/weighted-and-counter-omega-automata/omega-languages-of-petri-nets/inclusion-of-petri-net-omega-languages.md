# Inclusion of Petri net ω-languages is Π¹₂-complete

Let $(\mathcal P_z)_{z\in\mathbb N}$ be the source's Gödel numbering of nondeterministic real-time Büchi automata with four blind counters, over $\Gamma=\Sigma\cup\{A,B,0\}$, where $\Sigma$ is the fixed finite alphabet of the one-counter index problems (at least two letters) and the three extra symbols are fresh. Write $L(\mathcal P_z)$ for the infinite words with an accepting run.

The set of pairs of indices

$$
\{(z,z')\in\mathbb N^2 : L(\mathcal P_z) \subseteq L(\mathcal P_{z'})\}
$$

is $\Pi^1_2$-complete: after computably coding pairs by natural numbers, it belongs to $\Pi^1_2$ and every $\Pi^1_2$ set reduces to it by a total computable injection.

## Proof idea

For membership, Finkel and Skrzypczak invoke the upper bound for Turing machines reading infinite words. For hardness they use the corresponding complete one-counter problem. If $g$ is their injective computable translation of indices, the proof gives

$$
L(\mathcal A_z) \subseteq L(\mathcal A_{z'})\quad\Longleftrightarrow\quad L(\mathcal P_{g(z)}) \subseteq L(\mathcal P_{g(z')}).
$$

Here $\mathcal A_z$ is the source one-counter automaton with a zero test. The translation applies the same injective word code and adjoins the same disjoint error language on both sides.

## Depends on

- [Real-time Büchi automata with blind counters](real-time-buchi-blind-counter-automata.md)
- [Analytical hierarchy and computable injective reductions](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Turing-machine upper-bound argument for language comparison](turing-machine-comparison-upper-bound-input.md)
- [Inclusion and equivalence for one-counter ω-languages](../omega-languages-of-one-counter-automata/inclusion-of-one-counter-omega-languages.md)
- [Effective translation to four blind counters](four-blind-counter-index-translation.md)
- [Injectivity of the alternating padding code](effective-closedness-of-the-padding-code.md)
- [Disjointness of the padding-error language from the code image](effective-openness-of-padding-errors.md)

## Sources

- O. Finkel and M. Skrzypczak, “On the Expressive Power of Non-deterministic and Unambiguous Petri Nets over Infinite Words,” *Fundamenta Informaticae* 183(3–4), 243–291 (2021), [journal](https://doi.org/10.3233/FI-2021-2088), [arXiv:2107.04025v2](https://arxiv.org/abs/2107.04025v2), §5 (indexing) and Theorem 6.1(2) and its proof.
- O. Finkel, “Highly Undecidable Problems for Infinite Computations,” *RAIRO – Theoretical Informatics and Applications* 43(2), 339–364 (2009), [journal](https://doi.org/10.1051/ita/2009001), [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1), Theorem 3.15 (inclusion for one-counter automata).
