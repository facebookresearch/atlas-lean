# Local primitives of closed forms

Let $M$ be a finite-dimensional smooth real manifold without boundary, $O\subseteq M$ open, and $\omega$ a smooth real $k$-form on $O$, with $k\ge1$ and $d\omega=0$ on $O$. For every $p\in O$ there are an open set $V$ with $p\in V\subseteq O$ and a smooth $(k-1)$-form $\eta$ on $V$ such that

$$
d\eta=\omega|_V .
$$

Thus a closed form has a primitive as a germ at each point. The open set and the primitive may depend on the point; agreement of the primitives on overlaps is not asserted.

## Construction in a chart

Take a chart $\phi:W\to W'$ around $p$. Inside the open set $\phi(W\cap O)\subseteq\mathbb R^{\dim M}$ choose a ball $B$ centred at $\phi(p)$ and put $V=\phi^{-1}(B)$. Write $\psi:B\to V$ for the inverse of the restricted chart. The coordinate form $\alpha=\psi^*(\omega|_V)$ is smooth and closed on $B$. Apply the radial identity there: $\beta=K_k\alpha$ satisfies $d\beta=\alpha$ because $K_{k+1}(d\alpha)=0$. Transport $\beta$ back by setting $\eta=(\phi|_V)^*\beta$. Then $d\eta=(\phi|_V)^*\alpha=\omega|_V$, since $\psi\circ (\phi|_V)$ is the identity on $V$.

Here is why closedness and the last derivative equation can both be tested in the chosen chart. On an overlap, a change of coordinates $g$ sends a term $b\,dy^{i_1}\wedge\cdots\wedge dy^{i_j}$ to $(b\circ g)\,dg^{i_1}\wedge\cdots\wedge dg^{i_j}$. When differentiating this expression, the chain rule gives $d(b\circ g)=g^*(db)$, and all terms differentiating a $dg^{i}$ vanish: its second partial derivatives are symmetric while the wedge is alternating. This use of symmetry is local: multiply the coordinate function by a smooth cutoff supported in a ball in the overlap and equal to one around the point. Extending that product by zero gives a smooth function on Euclidean space with the same partial derivatives there. Thus $d(g^*\gamma)=g^*(d\gamma)$ on the overlap. Restriction to a smaller open set does not change these coordinate derivatives at its points. No contraction of $O$ or of $M$ is needed.

## Depends on

- [Smooth forms on an open set](../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/smooth-forms.md)
- [Exterior differentiation on an open set](../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/exterior-derivative.md)

## Proof depends on

- [Coordinate representative of a tangent form](../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/chart-form.md)
- [Smooth partition of unity on a closed set](../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md): on Euclidean space use a closed ball around the point and cover it by one larger open ball inside the overlap. The single partition function is the required cutoff.
- [Symmetry of mixed partial derivatives](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Radial homotopy on a star-shaped open set](../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/radial-homotopy-on-a-star-shaped-open.md)

## Sources

- R. Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), [Theorem 3.11, pp. 41–42](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=47), [§7.1, Definition 7.1 and (7.1), pp. 91–92](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=97), and [Theorem 10.17, pp. 131–132](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=137). The construction applies exactness on a ball to a chart representative.
- L. Sadun, *Notes on Differential Forms*, [arXiv:1604.07862v1, ch. 5, §3, Theorem 3.2, p. 37](https://arxiv.org/pdf/1604.07862v1#page=37), for positive-degree exactness on a manifold diffeomorphic to Euclidean space, as is a chart ball.
- [Differential geometry roadmap, §6.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L2428-L2435).
