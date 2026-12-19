# Finiteness of the n-Selmer group of an elliptic curve

For every elliptic curve $E$ over a number field $K$ and every positive integer $n \ge 1$, the $n$-Selmer group $\operatorname{Sel}^{(n)}(E/K)$ is finite.

Let $K$ be a number field, let $E$ be an elliptic curve over $K$, and let $n \ge 1$ be an integer. Then the $n$-Selmer group

$$
\operatorname{Sel}^{(n)}(E/K) = \ker\Bigl(H^1(G_K, E[n]) \longrightarrow \prod_v H^1(G_{K_v}, E(\bar{K}_v))\Bigr)
$$

is a finite abelian group annihilated by $n$.


This is the elliptic-curve case of item 2 of [Finiteness of the Selmer groups](../../cassels-tate-pairing/selmer-and-shafarevich-tate-groups/finiteness-of-selmer-groups.md).

## Proof sketch

Choose a finite set $S$ of places of $K$ containing all archimedean places, all finite places of bad reduction for $E$, and all finite places dividing $n$. By the unramified-inclusion page, $\operatorname{Sel}^{(n)}(E/K) \subseteq H^1(G_K, E[n]; S)$, the subgroup of classes unramified at every place outside $S$. For a finite $G_K$-module $M$, $H^1(G_K, M; S)$ is finite (Silverman, Lemma X.4.3, using Proposition VIII.1.6); with $M = E[n]$ this gives the finiteness of $\operatorname{Sel}^{(n)}(E/K)$, which is annihilated by $n$ because $E[n]$ is.

## Depends on

- [Selmer Group](../../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/the-selmer-group-of-an-elliptic-curve/selmer-group.md), for the definition of $\operatorname{Sel}^{(n)}(E/K)$

## Proof depends on

- [Unramifiedness of the n-Selmer group outside bad places and n](unramified-selmer-inclusion.md), for the inclusion $\operatorname{Sel}^{(n)}(E/K) \subseteq H^1(G_K, E[n]; S)$
- [Inflation, restriction and conjugation](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/inflation-restriction-and-conjugation.md), for the reduction of Lemma X.4.3 to trivial action
- [Selmer Group](../../../../RingTheory/not-yet-classified/finite-selmer-group.md), for the finiteness of $K(S, m)$ behind Proposition VIII.1.6

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter VIII, Proposition VIII.1.6, p. 213, and Chapter X, Lemma X.4.3, pp. 333–334, and Theorem X.4.2, pp. 333–334.
