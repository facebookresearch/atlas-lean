# The aperiodic domino problem for four-dimensional subshifts of finite type is Σ¹₁-complete

In dimension four the aperiodic domino problem already reaches its natural upper bound: it is as hard as asking whether a nondeterministic machine can return to a given state forever.

**Theorem.** The [aperiodic domino problem](aperiodic-domino-problem.md) for $\mathbb{Z}^4$ [subshifts of finite type](subshifts-and-the-aperiodic-domino-problem.md), whose input is a finite alphabet and a finite family $\mathcal{F}$ of four-dimensional patterns over it and whose question is whether $X_{\mathcal{F}}$ contains a configuration with no nonzero period, is [$\Sigma^1_1$-complete](../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md) under many-one reductions.

## Depends on

- [The aperiodic domino problem](aperiodic-domino-problem.md)
- [Subshifts of finite type, sofic and effective subshifts](subshifts-and-the-aperiodic-domino-problem.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The aperiodic domino problem is in Σ¹₁ in every dimension](aperiodic-domino-problem-is-in-sigma-1-1.md)
- [State Recurrence is Σ¹₁-complete](state-recurrence-is-sigma-1-1-complete.md)
- [A four-dimensional subshift of finite type whose aperiodic configurations encode state recurrence](z4-sft-aperiodicity-encodes-state-recurrence.md)

## Sources

- A. Callard and B. Hellouin de Menibus, "The Aperiodic Domino Problem in Higher Dimension", *39th International Symposium on Theoretical Aspects of Computer Science (STACS 2022)*, Leibniz International Proceedings in Informatics 219, 2022, Article 19, doi:[10.4230/LIPIcs.STACS.2022.19](https://doi.org/10.4230/LIPIcs.STACS.2022.19); numbering of arXiv:2202.07377v1: Theorem 17 in the case $d = 4$, with Section 4 for its proof and Proposition 10 for membership.
