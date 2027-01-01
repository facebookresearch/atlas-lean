# Recursive comprehension: RCA₀

The base theory $\mathsf{RCA}_0$ has the eight basic axioms $B$, the induction instances
$I(\varphi)$ for $\Sigma^0_1$ formulas $\varphi$, and the following **$\Delta^0_1$
comprehension** scheme:

$$
\bigl(\forall n\,(\varphi(n)\leftrightarrow\psi(n))\bigr)
\to \exists X\,\forall n\,(n\in X\leftrightarrow\varphi(n)).
$$

Here $\varphi$ is $\Sigma^0_1$, $\psi$ is $\Pi^0_1$, and $X$ is not free in $\varphi$.
Use universal closures, allowing number and set parameters in both schemes. The
agreement of the two predicates is a premise *inside* the comprehension axiom;
there is no requirement to establish their equivalence before forming the axiom.

## Depends on

- [Axioms of second-order arithmetic and provability](theories.md)
- [Formula classes for induction and comprehension](formula-classes.md)

## Proof depends on

None.

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, Definitions I.7.1–I.7.4.
