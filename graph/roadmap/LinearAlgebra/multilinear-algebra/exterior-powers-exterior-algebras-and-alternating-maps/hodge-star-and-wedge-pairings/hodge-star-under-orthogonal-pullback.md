# The Hodge star under orthogonal pullback

Let $A:\mathbb R^n\to\mathbb R^n$ be an orthogonal linear map. Use the same standard metric and orientation on source and target. For every $0\le k\le n$ and every smooth $k$-form $\alpha$ on $\mathbb R^n$,

$$
A^*(\star\alpha)=\det(A)\,\star(A^*\alpha).
$$

Thus pullback commutes with the star when $A$ preserves orientation and anticommutes when it reverses orientation.

## Proof

Fix $x$ and put $u=\alpha_{Ax}$. Write $T_j=\bigwedge^j A^*$ for the fibre map: on covectors $A^*\lambda=\lambda\circ A$. Since $A$ is orthogonal, so is its action on covectors. In an orthonormal coframe the inner product of two simple $k$-wedges is their Gram determinant; applying $A^*$ to every factor does not change any entry. Simple wedges span, so $T_k$ preserves inner products. Wedge products commute with $T$ by applying $A^*$ to each factor, while on the oriented unit top form $\omega$ one has $T_n\omega=\det(A)\omega$ by the determinant expansion.

For every test $k$-covector $b$, pull back $b\wedge\star u=\langle b,u\rangle_k\omega$. The result is

$$
T_k b\wedge T_{n-k}(\star u)
 =\det(A)\langle T_k b,T_k u\rangle_k\omega
 =T_k b\wedge\bigl(\det(A)\,\star T_k u\bigr).
$$

The $T_k b$ run through all $k$-covectors. Wedging with them separates $(n-k)$-covectors: the ordered wedge on each complementary set of coframe indices tests one coefficient. This gives the formula at $x$ and hence for the smooth forms, including variable coefficients.

For a function $f$, the two sides in degree zero both give $(f\circ A)\det(A)\omega$. For a top form $f\omega$ they both give $f\circ A$, since $\det(A)^2=1$. In the standard plane the reflection $A(x,y)=(-x,y)$ makes the unsigned formula fail already on $dx$: $A^*(\star dx)=dy$, but $\star(A^*dx)=-dy$.

## Depends on

- [The Euclidean Hodge star in an oriented orthonormal coframe](euclidean-hodge-star-on-covectors.md)
- [The determinant of a linear map](../../../determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)

## Proof depends on

- [The determinant pairing on simple wedges](determinant-pairing-on-simple-wedges.md)
- [Perfectness of the complementary-degree wedge pairing](perfect-wedge-pairing.md)
- [The determinant of a linear map in a finite basis](../../../determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det-to-matrix.md)

## Sources

- Reyer Sjamaar, *Manifolds and Differential Forms*, revised 2017, [§2.4, Example 2.12, p. 24](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=30), [Exercise 2.17(iii), p. 29](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=35), and [Exercise 3.20, p. 47](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=53). The last exercise asks for unsigned commutation under all orthogonal maps; the determinant factor above is a correction.
