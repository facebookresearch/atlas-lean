# The constructible levels carry definable well-orderings

In ZF there is a functional relation $\alpha \mapsto \le_{L_\alpha}$, defined by a formula of the
language of set theory, that assigns to every ordinal $\alpha$ a well-ordering $\le_{L_\alpha}$ of
$L_\alpha$. It is built by recursion on $\alpha$: for $x \in L_\alpha$ let $\beta_x$ be the least
$\beta < \alpha$ with $x \in \mathrm{Def}(L_\beta)$, and put $x \le_{L_\alpha} y$ when
$\beta_x < \beta_y$, or $\beta_x = \beta_y$ and $x \le_{\mathrm{Def}(L_{\beta_x})} y$ in the
well-ordering of $\mathrm{Def}(L_{\beta_x})$ obtained from $\le_{L_{\beta_x}}$. No choice principle is
used.

## Depends on

- [The constructible hierarchy and the constructible universe L](constructible-hierarchy.md)
- [Definable power set](definable-power-set.md)

## Proof depends on

- [The definable power set of a well-orderable set is well-orderable](definable-power-set-of-well-orderable-set.md)

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Proposition 2.35 and its proof,
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
