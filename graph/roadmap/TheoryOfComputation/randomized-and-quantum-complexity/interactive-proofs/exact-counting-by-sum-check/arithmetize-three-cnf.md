# Arithmetization of a 3-CNF formula

Let $\varphi(x_1,\ldots,x_n)$ be a 3-CNF formula, a conjunction of clauses
of at most three literals. Its arithmetization $P_\varphi$ over a finite
field replaces $x_i$ by $X_i$, negation by $a\mapsto 1-a$, disjunction by
$(a,b)\mapsto 1-(1-a)(1-b)$, and conjunction by multiplication. For example,
$x\lor y\lor\neg z$ gives $1-(1-X)(1-Y)Z$. The clause polynomials are kept
as factors rather than expanded into monomials.

## Expansion

A formal translation should specify its arithmetic expression or circuit
representation, including the values assigned to an empty clause and an
empty conjunction when the formula syntax admits them.

## Depends on

- [Arithmetic circuits over a field](../../../algebraic-complexity/arithmetic-circuits/arithmetic-circuit.md)

- [CNF formulas](../../../../Logic/propositional-logic/conjunctive-normal-form/cnf.md)
- [The three-literal clause bound](../../../np-completeness/satisfiability/3-satisfiability/is3.md)
- [Truth values of literals](../../../../Logic/propositional-logic/conjunctive-normal-form/satisfies.md)

## Proof depends on

None: this is a definition.

## Sources

- V. Kabanets, [*Complexity Theory*, Lecture 15](https://www2.cs.sfu.ca/~kabanets/407/lectures/lec15.pdf), July 6, 2017, §2, construction before Lemma 2.
- S. Arora and B. Barak, [*Computational Complexity: A Modern Approach*, January 2007 web draft](https://theory.cs.princeton.edu/complexity/book.pdf), §8.5.1, p. 158.
