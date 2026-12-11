# Turing-machine index problems used in the one-counter hardness proofs

The two source problems in Finkel’s reductions concern nondeterministic Turing machines $M_z$ on infinite words over $\Sigma=\{a,b\}$, with $z\in\mathbb N$ the machine index. Here $L(M_z)$ uses 1′-acceptance: some complete, nonoscillating run stays in the designated states throughout.

An expansion should supply the Castro–Cucker completeness proofs separately for the following index sets, using total computable **injective** reductions:

- **Universality:** indices $z$ for which $L(M_z)=\Sigma^\omega$. This is the source problem for Finkel’s Theorem 3.9.
- **Cofiniteness:** indices $z$ for which $\Sigma^\omega\setminus L(M_z)$ is finite. This is the source problem for Finkel’s Theorem 3.13; it is not the assertion that every input word is accepted.

For each problem the two proof targets are membership in $\Pi^1_2$ and a reduction from every $\Pi^1_2$ subset of $\mathbb N$. These are problems about **indices**, not classifications of the accepted languages as sets of infinite words.

## Depends on

- [1′-acceptance of infinite words by a Turing machine](one-prime-acceptance-of-infinite-words.md)
- [Analytical hierarchy and completeness under 1-reductions](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

None.

## Sources

- J. Castro and F. Cucker, [“Nondeterministic Ω-Computations and the Analytical Hierarchy”](https://doi.org/10.1002/malq.19890350406), 35 (1989), 333–342.
- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://doi.org/10.1051/ita/2009001), *RAIRO – Theoretical Informatics and Applications* 43 (2009), 339–364, Definitions 2.8–2.9 and 3.1–3.2, conventions on p. 348 and the proofs of Theorems 3.9 and 3.13, pp. 349–350, which identify the two Castro–Cucker inputs; [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1).
