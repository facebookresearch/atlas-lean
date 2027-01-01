# The aperiodic domino problem for sofic subshifts is Σ¹₁-complete in dimension at least 3

For every $d \ge 3$, deciding whether a given sofic subshift of $\Sigma^{\mathbb{Z}^d}$ contains an aperiodic configuration is $\Sigma^1_1$-complete; the problem lies outside the arithmetical hierarchy and is in particular undecidable.

**Theorem.** Let $d \ge 3$. The [aperiodic domino problem](aperiodic-domino-problem.md) for $\mathbb{Z}^d$ sofic subshifts, whose input is an SFT $X$ given by a finite family of forbidden patterns together with a letter-to-letter map $\pi$ and whose question is whether $\pi(X)$ contains a configuration with no nonzero period, is [$\Sigma^1_1$-complete](../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md) under many-one reductions.

## Depends on

- [The aperiodic domino problem](aperiodic-domino-problem.md)
- [Subshifts of finite type, sofic and effective subshifts](subshifts-and-the-aperiodic-domino-problem.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Non-recurrence of a Turing machine on the empty word is Π¹₁-complete](../../../../ComputerScience/databases/dependency-reasoning/chase-termination/empty-word-machine-nonrecurrence.md), for the
  recurrence problem that is reduced
- [Machine recurrence as aperiodicity of a three-dimensional sofic subshift](machine-recurrence-as-aperiodicity-in-dimension-three.md), for the case $d = 3$
- [Aperiodic configurations of three-dimensional sofic subshifts in higher dimension](aperiodic-configurations-in-higher-dimensional-lifts.md), for $d > 3$

## Remarks

The source's claims beyond the statement above.

- In dimension $2$ the problem is $\Pi^0_1$-complete for SFTs, sofic and effective subshifts alike, so the complexity jumps between dimensions $2$ and $3$; for SFTs, $\Sigma^1_1$-completeness is known from dimension $4$ (see [the SFT case](aperiodic-domino-problem-for-sfts-from-dimension-4.md)), and the three-dimensional SFT case is open; the source conjectures it to be arithmetical.

## Sources

- A. Callard and B. Hellouin de Menibus, "The Aperiodic Domino Problem in Higher Dimension", *39th International Symposium on Theoretical Aspects of Computer Science (STACS 2022)*, Leibniz International Proceedings in Informatics 219, 2022, Article 19, doi:[10.4230/LIPIcs.STACS.2022.19](https://doi.org/10.4230/LIPIcs.STACS.2022.19); numbering of arXiv:2202.07377v1: Theorem 11 with its proof in Section 3, Theorem 7 (State Recurrence, quoted from Harel), Theorem 4 (lifts of effective subshifts are sofic) and the summary table in Section 1.
