# Comprehension for universal set quantifiers: Π¹₁-CA₀

The system $\Pi^1_1\text{-}\mathsf{CA}_0$ has the basic axioms $B$, the set induction
axiom $I_{\mathrm{set}}$ and comprehension for $\Pi^1_1$ formulas. Explicitly, take the
universal closures of

$$
\exists X\,\forall n\,\bigl(n\in X\leftrightarrow\forall Y\,\theta(n,Y)\bigr),
$$

where $X,Y$ are distinct set variables, $\theta$ is arithmetical, and $X$ is not free
in $\theta$. Further free number and set parameters are permitted. The quantifier
$\forall Y$ occurs inside the predicate defining membership, not in the outer closure.

## Depends on

- [Axioms of second-order arithmetic and provability](theories.md)
- [Formula classes for induction and comprehension](formula-classes.md)

## Proof depends on

None.

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, Definitions I.2.4
  and I.5.1–I.5.2.
