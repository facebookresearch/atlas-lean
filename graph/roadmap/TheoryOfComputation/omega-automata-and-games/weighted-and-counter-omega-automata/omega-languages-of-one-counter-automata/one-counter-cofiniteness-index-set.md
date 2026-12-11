# Cofiniteness for real-time Büchi one-counter automata is Π¹₂-complete

Fix $\Omega=\{a,b,E,A,B,F,0\}$. For the effectively indexed real-time Büchi one-counter automata $C_z$ over $\Omega$, the set

$$
\{z\in\mathbb N : \Omega^\omega\setminus L(C_z)\text{ is finite}\}
$$

is $\Pi^1_2$-complete under total computable injective reductions. Cofiniteness counts omitted **infinite words**, not prefixes. It includes the case in which no word is omitted. This index set is not arithmetical.

**Proof sketch.** Finkel uses a computable pairing of positive positions to view one infinite word as a sequence of infinite words. Cofiniteness says that every such sequence of pairwise distinct words contains a word with an accepting run. The sequence is universally quantified; the accepting run is existentially quantified, and the accepted word’s position in the sequence is a number. For hardness, the composite machine coding of Lemmas 3.6–3.8 sends a Turing-machine index to a one-counter index whose language is cofinite exactly when the original language is cofinite. Castro and Cucker’s cofiniteness problem is the source of this reduction.

## Depends on

- [Real-time Büchi one-counter automata](real-time-buchi-one-counter-automata.md)
- [Analytical hierarchy and completeness under 1-reductions](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [The pairing function is computable](../../../degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md)
- [Arithmetical accepting-run codes](arithmetical-one-counter-run-codes.md)
- [The Turing-machine cofiniteness input](turing-machine-index-problem-proofs.md)
- [The three machine constructions in the one-counter coding](one-counter-coding-constructions.md)

## Sources

- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://doi.org/10.1051/ita/2009001), *RAIRO – Theoretical Informatics and Applications* 43 (2009), 339–364, Section 2.1, Lemmas 3.6–3.8 and Theorem 3.13 with its proof, p. 350; [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1).
