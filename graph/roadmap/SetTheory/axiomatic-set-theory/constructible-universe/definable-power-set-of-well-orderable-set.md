# The definable power set of a well-orderable set is well-orderable

Work in ZF, without the axiom of choice. If a set $X$ can be well-ordered, then $\mathrm{Def}(X)$
can be well-ordered. Moreover there is a functional relation, defined in ZF, that assigns to every
set $X$ with a well-ordering $\le_X$ a well-ordering $\le_{\mathrm{Def}(X)}$ of $\mathrm{Def}(X)$:
order the triples $(n, f, (x_1, \dots, x_n))$ with $f$ a code of a formula in $n + 1$ free
variables and $x_i \in X$ by $n$, then by a fixed well-ordering of the countable set of codes, then
lexicographically by $\le_X$; and order each $Y \in \mathrm{Def}(X)$ by the least triple that
defines it over $X$.

## Depends on

- [Definable power set](definable-power-set.md)

## Proof depends on

- [Definable power set](definable-power-set.md)
- [A well-ordering of the formula codes](../transitive-models-and-absoluteness/well-ordering-of-formula-codes.md), for the fixed well-ordering of the codes.
- [Lexicographic product of two well-orders](../../../Order/ordered-sets/lexicographic-product-of-well-orders.md): iterating it over $n$ gives the lexicographic well-ordering of $X^n$ induced by $\le_X$, uniformly in $n$; the triples are then ordered by $n$, the code and the tuple in turn.

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Proposition 2.13 and its proof,
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
