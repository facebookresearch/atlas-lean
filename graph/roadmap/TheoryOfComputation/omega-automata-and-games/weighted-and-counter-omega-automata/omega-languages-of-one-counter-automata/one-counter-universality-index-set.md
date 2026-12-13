# Universality for real-time Büchi one-counter automata is Π¹₂-complete

Fix $\Omega=\{a,b,E,A,B,F,0\}$. Let $C_z$ be the real-time Büchi one-counter automaton of index $z$ over $\Omega$, and $L(C_z)$ its language of infinite words. The universality index set

$$
\{z\in\mathbb N : L(C_z)=\Omega^\omega\}
$$

is $\Pi^1_2$-complete: it belongs to the second universal level of the analytical hierarchy, and every $\Pi^1_2$ subset of $\mathbb N$ reduces to it by a total computable injection. In particular the index set is not arithmetical.

**Proof sketch.** For membership, universality says that for every $\sigma\in\Omega^\omega$ there exists $r\in\{0,1\}^\omega$ coding an accepting run of $C_z$ on $\sigma$. The test on $z,\sigma,r$ is arithmetical. For hardness, Finkel reduces the Castro–Cucker universality problem for nondeterministic Turing machines on binary infinite words to this index set: the one-counter machine at the translated index accepts all of $\Omega^\omega$ exactly when the Turing machine accepts every binary word of infinite length.

## Depends on

- [Real-time Büchi one-counter automata](real-time-buchi-one-counter-automata.md)
- [Analytical hierarchy and completeness under 1-reductions](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Arithmetical accepting-run codes](arithmetical-one-counter-run-codes.md)
- [The Turing-machine universality input](turing-machine-index-problem-proofs.md)
- [The 1-reduction preserving and reflecting universality](turing-to-one-counter-universality-reduction.md)

## Sources

- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://doi.org/10.1051/ita/2009001), *RAIRO – Theoretical Informatics and Applications* 43 (2009), 339–364, Section 2.1 (the hierarchy and 1-reductions), Theorem 3.9 and its proof, p. 349; [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1).
