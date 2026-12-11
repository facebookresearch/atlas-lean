# ALC concept satisfiability with respect to general TBoxes is EXPTIME-hard

Given an explicitly written ALC concept $C$ and a finite [TBox](../../alc-description-logic/tbox.md) $T$ of general concept inclusions, decide whether $C$ is [satisfiable with respect to $T$](../../alc-description-logic/concept-satisfiable.md). This problem is EXPTIME-hard: every [EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md) problem reduces to it by a polynomial-time many-one reduction. Both $C$ and $T$ are inputs.

## Depends on

- [Concept Satisfiable](../../alc-description-logic/concept-satisfiable.md)
- [TBox](../../alc-description-logic/tbox.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

None.

## Expansion

Check the full text of Stockmeyer and Chandra, “Provably Difficult Combinatorial Games” (1979), <https://doi.org/10.1137/0208013>, for the rules and complexity of $G_5$, and the general-TBox lower-bound proof in Chapter 5 of Baader, Horrocks, Lutz and Sattler, *An Introduction to Description Logic* (Cambridge University Press, 2017), <https://doi.org/10.1017/9781139025355.005>. For the game route, separate the exact game and its hardness from the GCI encoding of winning-strategy trees. In particular, check when the goal formula is tested, which player is asked to win, the corresponding requirements on successors, both directions of the model–strategy equivalence, and the polynomial size of the encoding. Alternatively, check the original reduction cited in the survey.

## Sources

- F. Baader and U. Sattler, “An overview of tableau algorithms for description logics”, *Studia Logica* 69(1):5–40, 2001, <https://lat.inf.tu-dresden.de/research/papers/2001/BaaderSattler-StudiaLogica.pdf>, §5.2, p. 19 in the linked copy: ALC satisfiability with respect to general terminological axioms is EXPTIME-complete, citing K. Schild, *KR 1994*. The equality presentation and the reduction to one global concept are on pp. 17–18.
