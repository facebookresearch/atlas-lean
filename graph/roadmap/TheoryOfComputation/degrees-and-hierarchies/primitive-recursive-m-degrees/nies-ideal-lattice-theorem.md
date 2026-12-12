# Nies’s hereditary undecidability theorem for ideal lattices

Let $n\geq 1$ and let $B$ be an effectively dense $\Sigma^0_n$-Boolean algebra with distinct bottom and top classes. Let $\mathcal I(B)$ be the lattice of its $\Sigma^0_n$-ideals, ordered by inclusion. Then the first-order theory of $\mathcal I(B)$ is hereditarily undecidable: no decidable set of sentences lies between the valid sentences of the lattice language and the complete theory of this lattice.

## Proof sketch

Nies first treats a computably enumerable presentation. A computably enumerable separating ideal $I_0$ and a definition with parameters of each $\Sigma^0_3$-ideal containing $I_0$ give an interpretation of the inclusion order of $\Sigma^0_3$ sets in the two-sorted structure of the algebra and its computably enumerable ideals. In the ideal lattice, principal ideals represent the elements of the algebra. Nies applies transfer and relativizes the argument to an oracle.

## Expansion

The relativized proof has two inputs to separate: hereditary undecidability of the inclusion structure of the arithmetical sets used as the source of the interpretation, and the interpretation itself. For the latter, Nies constructs a separating ideal with infinite quotient (Lemma 2.2), defines each $\Sigma^0_3$-ideal containing that separating ideal (Lemma 2.3), and interprets the inclusion order of the $\Sigma^0_3$ sets in the two-sorted structure (Lemma 2.4) before relativizing.

## Depends on

- [Effective density of an arithmetically presented Boolean algebra](effective-density.md)
- [The lattice of arithmetical ideals of a Boolean presentation](ideal-lattice.md)
- [Hereditarily Undecidable](../../../Logic/model-theory/undecidable-theories/hereditarily-undecidable.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)

## Proof depends on

- [Transfer of hereditary undecidability through an interpretation with parameters](interpretation-transfer.md)

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, [“Undecidability of the degree structure of primitive recursive $m$-reducibility”](https://doi.org/10.1093/logcom/exae074), *Journal of Logic and Computation* **35**(4), exae074 (2025); numbering in [arXiv:2311.15253v1](https://arxiv.org/abs/2311.15253v1), “A note on the degree structure of primitive recursive $m$-reducibility”, §2, Theorem 2 (Nies).
- A. Nies, [“Intervals of the lattice of computably enumerable sets and effective Boolean algebras”](https://doi.org/10.1112/S0024609397003548), *Bulletin of the London Mathematical Society* **29**(6), 683–692 (1997), [author’s copy](https://www.cs.auckland.ac.nz/~nies/papers_till_09/NiesIntervalsCEsets.pdf), pp. 684–686, especially Theorem 2.1 and Remark (1), and Lemmas 2.2–2.4 on pp. 687–689.
