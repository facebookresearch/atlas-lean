# Bounded-rank equivalence of long finite linear orders

Let $k \ge 1$ be an integer and let $A$ and $B$ be finite linear orders, each with at least $2^k$
elements. Consider first-order logic with equality and just one nonlogical symbol, the strict order
relation $<$. For every sentence $\varphi$ in this language whose quantifier rank (maximum nesting
depth of quantifiers) is at most $k$,

$$
A \models \varphi \quad\Longleftrightarrow\quad B \models \varphi.
$$

## Expansion

- Source-check: verify the bound $2^k$ and the quantifier-rank formulation against Libkin's Theorem 3.6.

State and link the Duplicator's winning strategy as a separate proof prerequisite: under the size
bounds above, the Duplicator must win the $k$-round game from the empty position, whichever order
the Spoiler plays in on each round. Use the [game on finite binary relations](../../../../Logic/model-theory/ehrenfeucht-fra-ss-games-on-finite-binary-relati/duplicator-win.md)
with the strict order relation on each side.

## Depends on

- [Logics on finite structures as query languages](logics-on-finite-structures-as-query-languages.md)

## Proof depends on

- [Ehrenfeucht–Fraïssé theorem](ehrenfeuchtfraisse-theorem.md)

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, Theorem 3.6 (linear orders of length at least $2^k$) (not read; unverified).
- For the conventions, the Ehrenfeucht–Fraïssé page cites the same book, Section 3.2 and Definition 3.5 (game and partial isomorphisms), Definition 3.8 (quantifier rank) (not read; unverified).
