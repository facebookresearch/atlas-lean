# Weak Mordell–Weil theorem for elliptic curves

For every elliptic curve $E$ over a number field $K$ and every integer $n \ge 2$, the quotient group $E(K) / nE(K)$ is finite.

Let $K$ be a number field, let $E$ be an elliptic curve over $K$, and let $n \ge 2$ be an integer. Then the quotient of the Mordell–Weil group $E(K)$ by its subgroup $nE(K) = \{nP : P \in E(K)\}$ has finite cardinality:

$$
\bigl[E(K) : nE(K)\bigr] < \infty.
$$

## Proof sketch

The Kummer map into the $n$-Selmer group gives a group homomorphism $\delta_n \colon E(K) \to \operatorname{Sel}^{(n)}(E/K)$ whose kernel is exactly $nE(K)$, yielding an injective homomorphism

$$
0 \longrightarrow E(K)/nE(K) \longrightarrow \operatorname{Sel}^{(n)}(E/K).
$$

Because $\operatorname{Sel}^{(n)}(E/K)$ is finite for every $n \ge 1$, the quotient $E(K)/nE(K)$ is finite.

## Depends on

- [Mordell Weil](../../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/mordell-weil.md), for the finitely generated group $E(K)$

## Proof depends on

- [Mordell Weil](../../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/mordell-weil.md), since $G / nG$ is finite for every finitely generated abelian group $G$

## Informally uses

- [Kummer Map Selmer](../../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/the-selmer-group-of-an-elliptic-curve/kummer-map-selmer.md), for the Kummer homomorphism into the $n$-Selmer group
- [Ker kummer Map Selmer](../../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/the-selmer-group-of-an-elliptic-curve/ker-kummer-map-selmer.md), showing that the kernel of the Kummer map into $\operatorname{Sel}^{(n)}(E/K)$ is $nE(K)$
- [Finiteness of the n-Selmer group of an elliptic curve](finiteness-of-elliptic-selmer-group.md), giving finiteness of $\operatorname{Sel}^{(n)}(E/K)$, the classical route

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter VIII, Theorem VIII.1.1, p. 208, and Chapter X, the proof of Theorem X.4.2(b), p. 333.
