# Cofiniteness of real-time Büchi one-counter languages is Π¹₂-complete

Let $\Omega=\{a,b,E,A,B,F,0\}$ and let $(\mathcal C_z)_{z\in\mathbb N}$ be the effective enumeration of real-time Büchi one-counter automata over $\Omega$.
Write $L(\mathcal C_z)$ for the set of infinite words accepted by $\mathcal C_z$.

**Theorem.** The index set

$$
\{z\in\mathbb N : \Omega^\omega\setminus L(\mathcal C_z)\text{ is finite}\}
$$

is $\Pi^1_2$-complete under injective computable reductions. Cofiniteness allows zero missing words.

## Depends on

- [Real-time Büchi one-counter automata](real-time-buchi-one-counter-automata.md)
- [$\Pi^1_n$-completeness under injective reductions](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-complete.md)

## Proof depends on

- [The pairing function is computable](../../../degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md)
- [The first projection of the pairing function is computable](../../../degrees-and-hierarchies/arithmetical-hierarchy/computable-unpair-fst.md)
- [The second projection of the pairing function is computable](../../../degrees-and-hierarchies/arithmetical-hierarchy/computable-unpair-snd.md)

## Expansion

For membership, separate the coding of a sequence of infinite words by a single word from the arithmetical tests for pairwise distinctness and for an accepting run on a selected word.
For hardness, link the cofiniteness theorem for nondeterministic Turing machines on infinite words and the injective computable simulation of Lemmas 3.6–3.8. Record that the simulation preserves and reflects cofiniteness.

## Sources

- [Olivier Finkel, *Highly Undecidable Problems For Infinite Computations*][finkel2009highly], *RAIRO – Theoretical Informatics and Applications* 43(2), 2009, 339–364. Journal numbering: Definitions 2.8–2.9 (p. 343), Lemmas 3.6–3.8 and the indexing conventions (pp. 347–349), Theorem 3.13 and its proof (p. 350).

[finkel2009highly]: https://www.numdam.org/item/ITA_2009__43_2_339_0.pdf
