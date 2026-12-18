# Conservative reductions

A conservative reduction between two classes of first-order formulas is a computable translation that preserves satisfiability and satisfiability in a finite structure, in both directions.

Let $X$ and $Y$ be classes of first-order formulas whose membership is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). A *conservative reduction* from $X$ to $Y$ is a function $g : X \to Y$, computed on codes by a multi-stack machine as in [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md), such that for every $\psi \in X$:

1. $\psi$ is satisfiable if and only if $g(\psi)$ is satisfiable;
2. $\psi$ is finitely satisfiable if and only if $g(\psi)$ is finitely satisfiable.

Here formulas may contain equality and function symbols, structures have nonempty universes, a formula is *satisfiable* when it holds in some structure under some assignment of its free variables, and it is *finitely satisfiable* when it holds so in some structure with a finite universe.

The page assumes that formulas are built from the variables $v_0, v_1, v_2, \dots$ and from relation and function symbols indexed, at each arity, by natural numbers, and that they are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, which.

## Remarks

The source's claims beyond the statement above. Börger, Grädel and Gurevich define a conservative reduction from $X$ to $Y$, for recursive classes $X$ and $Y$ of formulae, as a recursive function from $X$ to $Y$ under which each formula is satisfiable exactly when its image is, and finitely satisfiable exactly when its image is (Definition 2.1.35, p. 37); their $\mathrm{Fin\text{-}sat}(X)$ is the set of formulae in $X$ with a finite model (Definition 2.1.27, p. 33). The page reads "recursive" as computable by a multi-stack machine and adds the coding of formulas.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2); read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf), whose printed page numbers are used: Section 2.1, Definition 2.1.27 (p. 33) and Definition 2.1.35 (p. 37).
