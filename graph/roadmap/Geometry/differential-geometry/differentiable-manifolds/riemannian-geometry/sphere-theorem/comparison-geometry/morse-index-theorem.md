# Morse index theorem for geodesics

Along a geodesic segment $\gamma : [a, b] \to M$ in a Riemannian manifold, the Morse index of the index form $I$ on piecewise-smooth normal vector fields vanishing at both endpoints is finite and equals the sum of the multiplicities of all interior conjugate points to $\gamma(a)$ along $\gamma$.

Let $(M, g)$ be a smooth finite-dimensional Riemannian manifold without boundary and let $\gamma : [a, b] \to M$ ($a < b$) be a nonconstant geodesic. Let $\mathcal{V}_0(\gamma)$ be the real vector space of piecewise-smooth normal vector fields $V \perp \dot\gamma$ along $\gamma$ with $V(a) = 0$ and $V(b) = 0$ (tangential components contribute nonnegative energy with no curvature term, so the index and nullity on all proper fields agree).

Define the **index** $\operatorname{ind}(\gamma)$ as the maximum dimension of a subspace of $\mathcal{V}_0(\gamma)$ on which the index form $I$ is negative definite, and define the **multiplicity** $\mu(t)$ of $t \in (a, b]$ as the dimension of the space of Jacobi fields along $\gamma$ vanishing at both $a$ and $t$. Then there are only finitely many conjugate times $t \in (a, b)$ along $\gamma$, the index is finite, and

$$\operatorname{ind}(\gamma) = \sum_{t \in (a, b)} \mu(t).$$

Moreover, the nullity $\dim(\ker I)$ on $\mathcal{V}_0(\gamma)$ equals $\mu(b)$. In particular, if $\gamma$ contains an interior conjugate point to $\gamma(a)$, then $\gamma$ fails to minimize length between its endpoints.

## Depends on

- [Second variation of energy and the index form](second-variation-and-index-form.md)
- [Conjugate times along a geodesic](../../covariant-derivatives-along-curves-jacobi-fields/are-conjugate-along.md)

## Proof depends on

- [Second variation of energy and the index form](second-variation-and-index-form.md)
- [Jacobi fields along a geodesic](../../covariant-derivatives-along-curves-jacobi-fields/is-jacobi-field.md)
- [Conjugate times along a geodesic](../../covariant-derivatives-along-curves-jacobi-fields/are-conjugate-along.md)

## Sources

- J. Milnor, [*Morse Theory*](https://doi.org/10.1515/9781400881802), Annals of Mathematics Studies 51, Princeton University Press, 1963, Part III, §15, Theorem 15.1, pp. 83–88.
- J. M. Lee, [*Introduction to Riemannian Manifolds*](https://doi.org/10.1007/978-3-319-91755-9), 2nd ed., Springer GTM 176, 2018, Ch. 10, §10.3 (conjugate points and non-minimality).
