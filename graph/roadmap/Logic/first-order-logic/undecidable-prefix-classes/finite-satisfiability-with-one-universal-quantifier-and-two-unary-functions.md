# Finite satisfiability of sentences with one universal quantifier and two unary functions is undecidable

No algorithm decides whether a sentence $\forall x\, \varphi$ has a finite model, where $\varphi$ is a quantifier-free formula built with equality from the variable $x$ and two unary function symbols, with no relation symbols and no constants. In the notation of [prefix-vocabulary classes](prefix-vocabulary-classes.md), finite satisfiability is undecidable for $[\forall, (0), (2)]_=$.

## Expansion

A good expansion starts by checking the class, without constants, and the three results below that together give the statement, at their locators. The page on [sentences with one universal quantifier and two unary functions or one binary function](one-universal-quantifier-with-function-symbols.md) states that every first-order sentence translates effectively into this class, preserving finite satisfiability. The expansion then adds and links a page for Trakhtenbrot's theorem, that finite satisfiability of first-order sentences is undecidable; the two give this result. The page on [satisfiability of relational calculus queries](../../../ComputerScience/databases/query-language-expressiveness/satisfiability-of-relational-calculus-queries-is-undecidable.md) states a closely related result for database queries.

## Depends on

- [Prefix-vocabulary classes](prefix-vocabulary-classes.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Sentences with one universal quantifier and two unary functions or one binary function are undecidable](one-universal-quantifier-with-function-symbols.md): the translation preserves finite satisfiability.

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2), Theorem 4.0.1 (the class is a conservative reduction class), Definition 2.1.35 (conservative reductions, which preserve finite satisfiability) and Theorem 2.1.30 (Trakhtenbrot's theorem) (not read; unverified).
- Y. Gurevich, "The decision problem for standard classes", *The Journal of Symbolic Logic* 41(2):460–464, 1976, doi:[10.2307/2272244](https://doi.org/10.2307/2272244), Main Theorem in Section 2, with the proof for two unary functions in Section 3 (not read; unverified).
