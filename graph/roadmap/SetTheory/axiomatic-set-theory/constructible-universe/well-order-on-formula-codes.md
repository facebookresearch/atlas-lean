# A fixed well-order on formula codes in ZF

Let $\mathrm{Form}$ be the set of internal codes of formulas in the language of set theory,
with variables indexed by the natural numbers. ZF proves that $\mathrm{Form}$ is countable:
there is an injection from $\mathrm{Form}$ into the set $\omega$ of natural numbers.

There is a parameter-free formula $W(f,g)$ of set theory such that ZF proves that the relation
$f \le_{\mathrm{Form}} g$ given by $W(f,g)$ on $\mathrm{Form}$ is a well-order. The same order
applies to all codes, regardless of the number of free variables or the set over which the
formulas are interpreted. Neither assertion assumes the axiom of choice.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)
- [Codes of formulas and internal satisfaction](../transitive-models-and-absoluteness/codes-of-formulas-and-satisfaction.md)

## Proof depends on

- [The cumulative hierarchy in ZF](../rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md), for the finite stages containing the codes.
- Finite recursion and the usual well-order of $\omega$ in ZF.

## Expansion

A breakdown in ZF should state the finite-stage coding of hereditarily finite sets, the
compatibility of the codes across stages and the parameter-free definition of the comparison.

## Sources

The countability and well-ordering assertions are derived here. The reference is for the
formula coding convention and the use of a fixed order on codes only.

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Definition 2.1 and the proof of
  Proposition 2.13 (not read; unverified), <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
