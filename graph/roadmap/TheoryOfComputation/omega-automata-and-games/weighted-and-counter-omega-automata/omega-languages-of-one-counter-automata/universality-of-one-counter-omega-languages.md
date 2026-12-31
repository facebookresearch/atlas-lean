# Universality of real-time Büchi one-counter automata is Π¹₂-complete

Whether a real-time Büchi one-counter automaton accepts every infinite word over its alphabet is $\Pi^1_2$-complete, at the second level of the analytical hierarchy, far beyond the arithmetical hierarchy.

**Theorem.** The universality problem for [real-time Büchi one-counter automata](real-time-buchi-one-counter-automata.md) over the alphabet $\Omega$ is $\Pi^1_2$-complete: the set $\{z\in\mathbb N: L(\mathcal C_z)=\Omega^\omega\}$ is $\Pi^1_2$-complete.

The same holds for the cofiniteness problem ($\Omega^\omega\setminus L(\mathcal C_z)$ finite; Theorem 3.13 of the source), and both problems are $\Pi^1_2$-complete for context-free $\omega$-languages given by Büchi pushdown automata (Corollaries 3.12 and 3.14). In particular they are not arithmetical, hence highly undecidable.

## Depends on

- [Real-time Büchi one-counter automata](real-time-buchi-one-counter-automata.md)
- [$\Pi^1_n$-completeness under injective reductions](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-complete.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [One counter simulates several counters on padded words](several-counters-simulated-by-one-on-padded-words.md)
- [Real-time Büchi counter automata for Σ¹₁ sets of infinite words](real-time-counter-automata-for-sigma-one-one-sets.md)
- [The complement of the nested padded codes is a real-time one-counter ω-language](complement-of-nested-geometric-padding.md)
- [The analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), for the class $\Pi^1_2$ of a
  universal function quantifier in front of a $\Sigma^1_1$ condition, its closure under number quantifiers, and the place of the arithmetical
  sets in $\Delta^1_1$

## Sources

- Olivier Finkel, "Highly Undecidable Problems For Infinite Computations", *RAIRO - Theoretical Informatics and Applications* 43(2), 2009, pp. 339–364, doi:[10.1051/ita/2009001](https://doi.org/10.1051/ita/2009001); read in arXiv:0901.0373v1 ([arXiv](https://arxiv.org/abs/0901.0373v1)), whose numbering is used: Theorem 3.9 and its proof (Lemmas 3.6–3.8 for the reductions), Corollary 3.12, Theorem 3.13 and Corollary 3.14.
