# State Recurrence is Σ¹₁-complete

State Recurrence is $\Sigma^1_1$-complete under many-one reductions: the input consists of a nondeterministic Turing machine $M$ and a designated state $q_0$, and the question is whether some run on the empty input visits $q_0$ infinitely often.

## Depends on

- [State Recurrence on the empty input](state-recurrence.md)
- [The analytical class Σ¹₁ and hardness under many-one reductions](../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

None.

## Expansion

Separate the analytical upper bound for the existence of a recurring run from the hardness argument in Harel's Corollary 6.2. The latter is the direction used to prove hardness of the aperiodic domino problem.

## Sources

- Antonin Callard and Benjamin Hellouin de Menibus, [*The Aperiodic Domino Problem in Higher Dimension*](https://doi.org/10.4230/LIPIcs.STACS.2022.19), STACS 2022, §2.2, Theorem 7, p. 19:4, citing Corollary 6.2 of David Harel, [*Effective transformations on infinite trees, with applications to high undecidability, dominoes, and fairness*](https://doi.org/10.1145/4904.4993), *Journal of the ACM* 33 (1986), 224–248.
