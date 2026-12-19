# Index problems for Turing machines on infinite words

Fix $\Sigma=\{a,b\}$ and let $\mathcal M_z$ be the nondeterministic Turing machine of index $z$ with $1'$-acceptance. Write $W_z=L(\mathcal M_z)\subseteq\Sigma^\omega$. Castro and Cucker's word-language problems used by Finkel are:

- $W_z\ne\varnothing$ and $W_z$ infinite, each $\Sigma^1_1$-complete as a set of indices $z$;
- $W_z=\Sigma^\omega$, $\Pi^1_2$-complete as a set of indices $z$;
- $W_y\subseteq W_z$ and $W_y=W_z$, each $\Pi^1_2$-complete as a set of index pairs $(y,z)$.

Completeness is under total computable injective reductions.

## Depends on

- [One-prime acceptance of infinite words by Turing machines](one-prime-acceptance.md)
- [Analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

None.

## Expansion

Separate the five word-language index sets and their completeness proofs. The inputs here are machines on infinite words, not tiling systems on pictures.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). §5, the paragraph before Theorem 5.6 and the proofs of Theorems 5.9 and 5.10 (word-language results attributed to Castro and Cucker) in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).
