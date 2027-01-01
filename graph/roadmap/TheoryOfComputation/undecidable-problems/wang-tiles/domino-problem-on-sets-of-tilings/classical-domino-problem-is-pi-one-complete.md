# The classical domino problem is $\Pi^0_1$-complete

For [the classical and nearest-neighbor domino problems](classical-and-nearest-neighbor-domino-problems.md):

**Theorem (Berger).** The set of yes-instances of the classical domino problem is $\Pi^0_1$-complete under computable
many-one reductions. The same is true for the nearest-neighbor restriction: every subshift of finite type can be
computably recoded as one given by nearest-neighbor forbidden patterns without changing whether it is empty.

## Depends on

- [The classical and nearest-neighbor domino problems](classical-and-nearest-neighbor-domino-problems.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Every recognizable predicate many-one reduces to the halting set](../../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)
- [$\Sigma_1$ is the class of recursively enumerable predicates](../../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)

## Expansion

This page becomes ready once:

- A page states a computable many-one reduction from the complement of the halting problem to the classical domino problem, using Berger's or Robinson's simulation of Turing-machine computations in nested square frames (proof prerequisite; not yet stated).
- A page states the compactness criterion that $X_F$ is nonempty exactly when every finite square admits an $F$-admissible pattern, yielding $\Pi^0_1$ membership for arbitrary finite forbidden patterns (proof prerequisite; not yet stated).

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and P. Vanier, "Decision problems on geometric tilings", *Theoretical Computer Science* 1067, article 115756, 2026, doi:10.1016/j.tcs.2026.115756; read in arXiv:2409.11739v2: Definition 1 and Theorem 2, including the nearest-neighbor recoding immediately after Theorem 2, with the numbering of that version.
