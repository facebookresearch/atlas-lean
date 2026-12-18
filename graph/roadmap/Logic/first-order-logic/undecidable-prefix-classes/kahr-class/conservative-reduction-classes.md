# Conservative reduction classes

A conservative reduction class is a class of first-order formulas into which every first-order formula is computably translated with satisfiability and finite satisfiability preserved.

A class $X$ of first-order formulas whose membership is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) is a *conservative reduction class* if there is a [conservative reduction](conservative-reductions.md) from the class of all first-order formulas, with equality and function symbols allowed, to $X$: a function $g$ computed on codes by a multi-stack machine that sends each first-order formula $\psi$ to a formula $g(\psi) \in X$ such that $\psi$ is satisfiable if and only if $g(\psi)$ is satisfiable, and $\psi$ is finitely satisfiable if and only if $g(\psi)$ is finitely satisfiable.

The page assumes the coding of formulas of [Conservative reductions](conservative-reductions.md).

## Remarks

Börger, Grädel and Gurevich define a conservative reduction class as a formula class to which every first-order formula is mapped by a single conservative reduction (Definition 2.1.35, p. 37). Their Exercise 2.1.7 (p. 24) asks to show that the formulae of the pure predicate calculus form a reduction class by eliminating function symbols and equality; the page therefore counts formulae with function symbols and equality among the first-order formulae of that definition. The page adds the coding of formulas.

## Depends on

- [Conservative reductions](conservative-reductions.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2); read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf), whose printed page numbers are used: Section 2.1, Exercise 2.1.7 (p. 24) and Definition 2.1.35 (p. 37).
