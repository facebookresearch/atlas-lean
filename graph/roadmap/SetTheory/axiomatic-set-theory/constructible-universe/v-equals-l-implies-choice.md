# V = L implies the axiom of choice

$$\mathrm{ZF} \vdash (V = L) \to \mathrm{AC}.$$

More precisely, ZF defines, by recursion on $\alpha$, a well-ordering $\le_{L_\alpha}$ of each
$L_\alpha$; under $V = L$ every set $X$ is a subset of some $L_\alpha$ and is well-ordered by the
restriction of $\le_{L_\alpha}$. So every set can be well-ordered, and ZF proves that this
well-ordering principle is equivalent to the axiom of choice.

## Depends on

- [Axiom of constructibility V = L](axiom-of-constructibility.md)
- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../zermelo-fraenkel-axioms/zfc-axioms.md)

## Proof depends on

- [The constructible levels carry definable well-orderings](well-ordering-of-constructible-levels.md)
- [Every ordinal is constructible](every-ordinal-is-constructible.md)

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Section 2.4.1: Proposition 2.35 and
  Theorem 2.36, and Exercise 2.7 (AC is equivalent in ZF to the statement that every set can be
  well-ordered), <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
