# The Hodge star under orthogonal pullback

Give $\mathbb R^n$ its standard Euclidean metric and orientation, and let $\star$ be the [Euclidean Hodge star](euclidean-hodge-star-on-covectors.md) on alternating forms. Let $A:\mathbb R^n\to\mathbb R^n$ be an orthogonal linear map (a linear isometry), with [determinant](../determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md) $\det(A)$. For every $0\le k\le n$ and every smooth ($C^\infty$) $k$-form $\alpha$ on $\mathbb R^n$, that is, a smooth map $x\mapsto\alpha_x$ from $\mathbb R^n$ to the alternating $k$-forms on $\mathbb R^n$,

$$
A^*(\star\alpha)=\det(A)\,\star(A^*\alpha)
$$

at every point $x\in\mathbb R^n$. Both pullbacks evaluate the coefficient form at $Ax$ before pulling back its covectors at $x$: $(A^*\beta)_x(v_1,\dots,v_j)=\beta_{Ax}(Av_1,\dots,Av_j)$.

## Sources

- Reyer Sjamaar, *Manifolds and Differential Forms*, revised 2017, [§2.4, Example 2.12, p. 24](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=30), [Exercise 2.17(iii), p. 29](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=35), and [Exercise 3.20, p. 47](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=53). The last exercise poses the identity in unsigned form; Section 2.4 and Example 2.12 give the Hodge-star convention, and Exercise 2.17(iii) poses the wedge–inner-product identity for constant forms. The determinant-signed identity for all orthogonal maps, including reflections, is derived here.
