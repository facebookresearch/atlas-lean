# Arithmetical comprehension: ACA₀

The axioms of $\mathsf{ACA}_0$ are the eight basic axioms $B$, the set induction axiom
$I_{\mathrm{set}}$ and the universal closures of

$$
\exists X\,\forall n\,(n\in X\leftrightarrow\varphi(n))
$$

for every arithmetical formula $\varphi(n)$ in which $X$ is not free. The formula can
quantify over numbers without bounds and use free number and set parameters, but cannot
quantify over sets. The induction axiom concerns membership in a set, not induction for
arbitrary $L_2$-formulas.

## Depends on

- [Axioms of second-order arithmetic and provability](theories.md)
- [Formula classes for induction and comprehension](formula-classes.md)

## Proof depends on

None.

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, Definitions I.2.4
  and I.3.1–I.3.2.
