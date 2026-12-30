# ALC concept satisfiability with respect to general TBoxes is EXPTIME-hard

Given an explicitly written ALC concept $C$ and a finite [TBox](../../alc-description-logic/tbox.md) $T$ of general concept inclusions, decide whether $C$ is [satisfiable with respect to $T$](../../alc-description-logic/concept-satisfiable.md). This problem is EXPTIME-hard: every [EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md) problem reduces to it by a polynomial-time many-one reduction. Both $C$ and $T$ are inputs.

## Depends on

- [Concept Satisfiable](../../alc-description-logic/concept-satisfiable.md)
- [TBox](../../alc-description-logic/tbox.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [Models TBox](../../alc-description-logic/models-tbox.md)
- [Exponential-time membership](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/in-exptime.md), for one-tape machines
- [Halted configurations are fixed by a step](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/step-of-halted.md)
- [A Turing step has radius one](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/reading-a-turing-machine-step-in-a-three-cell-wi/marked-cell-step.md)

## Expansion

The route is a direct reduction from one-tape machines with exponential running time. An element of a model stands for one cell at one time, the concept names hold the binary digits of the time and of the position and the letter in the cell, and three roles lead to the three neighbouring cells one step earlier. The pages under Proof depends on are what this reduction uses, once a one-tape machine for the problem is given.

What is missing is the passage to such a machine. The class EXP of the statement is defined by [multi-tape machines](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dtime.md) over the binary alphabet. A good expansion adds a page which says that every language in EXP is decided by a one-tape machine within $2^{C (n + 1)^d}$ steps for some constants $C$ and $d$, that is, that it has the exponential-time membership linked above. It follows from a simulation of several tapes on one tape with a quadratic overhead, for which a textbook theorem has to be found as the source. The page on the [quadratic overhead of the single-tape emulation](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/quadratic-overhead-of-single-tape-simulation/exists-tm0-run-of-tm2-run.md) is about multi-stack machines and does not give it. With this page the reduction can get a page for the TBox and one for the equivalence between its models and the accepting runs.

## Sources

- F. Baader and U. Sattler, “An overview of tableau algorithms for description logics”, *Studia Logica* 69(1):5–40, 2001, <https://lat.inf.tu-dresden.de/research/papers/2001/BaaderSattler-StudiaLogica.pdf>, §5.2, p. 19 in the linked copy: ALC satisfiability with respect to general terminological axioms is EXPTIME-complete, citing K. Schild, *KR 1994*. The equality presentation and the reduction to one global concept are on pp. 17–18.
- The direct reduction from one-tape machines, whose prerequisites are listed above, is derived here.
