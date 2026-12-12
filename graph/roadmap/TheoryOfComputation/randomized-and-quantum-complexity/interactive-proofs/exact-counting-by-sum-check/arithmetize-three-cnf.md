# Arithmetization of a 3-CNF formula

The formula input is $\langle 1^n,\varphi\rangle$: the unary header declares
$n\ge 0$ variables $x_1,\ldots,x_n$, whether or not they occur, and
$\varphi$ is a conjunction of clauses of at most three literals on those
variables. Its arithmetization $P_\varphi$ over a finite field replaces
$x_i$ by $X_i$, negation by $a\mapsto 1-a$, disjunction by
$(a,b)\mapsto 1-(1-a)(1-b)$, and conjunction by multiplication. The empty
clause has polynomial $0$ (false); the empty conjunction of clauses has
polynomial $1$ (true). For example, $x\lor y\lor\neg z$ gives
$1-(1-X)(1-Y)Z$. The clause polynomials are kept as factors rather than
expanded into monomials.

## Expansion

Specify the translation from the encoded formula to a factored arithmetic
expression or circuit on its declared inputs.

## Depends on

- [Arithmetic circuits over a field](../../../algebraic-complexity/arithmetic-circuits/arithmetic-circuit.md)
- [CNF formulas](../../../../Logic/propositional-logic/conjunctive-normal-form/cnf.md)
- [Satisfaction of a clause](../../../../Logic/propositional-logic/conjunctive-normal-form/satisfies-2.md)
- [Satisfaction of a conjunction of clauses](../../../../Logic/propositional-logic/conjunctive-normal-form/satisfies-3.md)
- [The three-literal clause bound](../../../np-completeness/satisfiability/3-satisfiability/is3.md)
- [Truth values of literals](../../../../Logic/propositional-logic/conjunctive-normal-form/satisfies.md)

## Proof depends on

None: this is a definition.

## Sources

- Brown University CS195Y, [Lecture 17](https://cs.brown.edu/courses/cs195y/2016/notes/lec17.html), March 9, 2016, “Overview of Formal Logic” (the empty clause and the empty CNF).
- V. Kabanets, [*Complexity Theory*, Lecture 15](https://www2.cs.sfu.ca/~kabanets/407/lectures/lec15.pdf), July 6, 2017, §2, construction before Lemma 2.
- S. Arora and B. Barak, [*Computational Complexity: A Modern Approach*, January 2007 web draft](https://theory.cs.princeton.edu/complexity/book.pdf), §8.5.1, p. 158.
