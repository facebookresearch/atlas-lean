# State Recurrence is Σ¹₁-complete

Deciding whether a nondeterministic machine can keep returning to a given state forever is the standard analytical complete problem that the aperiodic domino problem is reduced from.

**Theorem.** The [State Recurrence](state-recurrence-problem.md) problem, whose input is a nondeterministic Turing machine $\mathcal{M}$ together with one of its states $q_0$, and whose question is whether $\mathcal{M}$ has a run on the empty input in which $q_0$ is visited infinitely often, is [$\Sigma^1_1$-complete](../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md) under many-one reductions.

## Depends on

- [The State Recurrence problem](state-recurrence-problem.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

None.

## Sources

- D. Harel, "Effective transformations on infinite trees, with applications to high undecidability, dominoes, and fairness", *Journal of the ACM* 33(1):224–248, 1986, doi:[10.1145/4904.4993](https://doi.org/10.1145/4904.4993): Corollary 6.2.
- A. Callard and B. Hellouin de Menibus, "The Aperiodic Domino Problem in Higher Dimension", *39th International Symposium on Theoretical Aspects of Computer Science (STACS 2022)*, Leibniz International Proceedings in Informatics 219, 2022, Article 19, doi:[10.4230/LIPIcs.STACS.2022.19](https://doi.org/10.4230/LIPIcs.STACS.2022.19); numbering of arXiv:2202.07377v1: Theorem 7, which quotes Harel's corollary in the form stated here.
