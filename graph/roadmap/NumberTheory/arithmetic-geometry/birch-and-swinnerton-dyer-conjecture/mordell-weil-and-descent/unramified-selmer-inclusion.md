# Unramifiedness of the n-Selmer group outside bad places and n

For an elliptic curve $E$ over a number field $K$ and an integer $n \ge 1$, every class in the $n$-Selmer group $\operatorname{Sel}^{(n)}(E/K)$ is unramified outside the finite set of places dividing $\infty$, $n$, or the bad reduction primes of $E$.

Let $K$ be a number field, let $E$ be an elliptic curve over $K$, and let $n \ge 1$ be a positive integer. Let $\operatorname{Sel}^{(n)}(E/K)$ be the subgroup of classes in $H^1(G_K, E[n])$ whose image in $H^1(G_K, E(\bar K))$ restricts to zero in $H^1(G_{K_v}, E(\bar K))$ for every place $v$ of $K$, archimedean or finite, where $G_{K_v}$ acts through the restriction map $G_{K_v} \to G_K$. Let $S$ be a finite set of places of $K$ containing all archimedean places, all finite places at which $E$ has bad reduction, and all finite places dividing $n$. Let $H^1(G_K, E[n]; S)$ be the subgroup of classes in $H^1(G_K, E[n])$ whose restriction to the inertia group $I_v \subseteq G_{K_v}$ is trivial for every place $v \notin S$. Then

$$
\operatorname{Sel}^{(n)}(E/K) \subseteq H^1(G_K, E[n]; S).
$$

## Expansion

Statement prerequisites:

- [Selmer Group](../../../../AlgebraicGeometry/elliptic-curves/the-selmer-group-of-an-elliptic-curve/selmer-group.md)

Proof prerequisites:

- [Selmer Group](../../../../AlgebraicGeometry/elliptic-curves/the-selmer-group-of-an-elliptic-curve/selmer-group.md)
- [Néron–Ogg–Shafarevich criterion, easy direction](../../../../AlgebraicGeometry/elliptic-curves/good-reduction-torsion-unramified.md)

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter X, Lemma X.4.3 (p. 333) for $H^1(G_K, E[n]; S)$ and Corollary X.4.4 (p. 334).
