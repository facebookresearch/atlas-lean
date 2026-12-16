# De Rham's theorem

Integration of smooth differential forms over smooth singular chains induces a natural graded-algebra isomorphism between the de Rham cohomology $H^*_{\mathrm{dR}}(M)$ and real singular cohomology $H^*_{\mathrm{sing}}(M; \mathbb{R})$ of every smooth manifold $M$.

Let $M$ be a Hausdorff, second-countable smooth finite-dimensional manifold without boundary. For each $k \ge 0$, integrating a closed smooth $k$-form $\omega \in \Omega^k(M)$ over smooth singular $k$-simplices $\sigma : \Delta^k \to M$ defines a smooth singular $k$-cocycle $\mathcal{I}(\omega)$ taking $\sigma$ to $\int_{\Delta^k} \sigma^* \omega$.

By Stokes' theorem on simplices, $\mathcal{I}$ commutes with coboundaries and descends to the **de Rham homomorphism** $\mathcal{I}_*$ from $H^k_{\mathrm{dR}}(M)$ to $H^k_{\mathrm{sing}}(M; \mathbb{R})$ (identifying smooth and continuous singular cohomology). **De Rham's theorem** states that:

**Vector-space isomorphism.** For every $k \ge 0$, the de Rham map is a natural isomorphism of real vector spaces:

$$\mathcal{I}_* : H^k_{\mathrm{dR}}(M) \xrightarrow{\;\sim\;} H^k_{\mathrm{sing}}(M; \mathbb{R}).$$

**Algebra isomorphism.** Under the wedge product on $H^*_{\mathrm{dR}}(M)$ and the cup product on $H^*_{\mathrm{sing}}(M; \mathbb{R})$, $\mathcal{I}_*$ is an isomorphism of graded $\mathbb{R}$-algebras (equivalently formulated over smooth singular cubes or simplices).

In particular, the de Rham cohomology of $M$ depends only on the homotopy type of $M$.

## Depends on

- [De Rham complex and de Rham cohomology](de-rham-complex-and-cohomology.md)
- [Singular cohomology with coefficients](../../../../../../Topology/algebraic-topology/homology-cohomology/singular-cohomology-and-cup-products/singular-cohomology-coefficients.md)
- [Cup product](../../../../../../Topology/algebraic-topology/homology-cohomology/singular-cohomology-and-cup-products/cup-product.md)
- [Integrating a differential form on parametrised cubes](../../periods-of-differential-forms/integration-on-parametrised-cubes.md)

## Proof depends on

- [Mayer–Vietoris sequences for de Rham cohomology](mayer-vietoris-for-de-rham-cohomology.md)
- [Poincaré lemma for de Rham cohomology of Euclidean space](poincare-lemma-euclidean.md)
- [Singular cohomology with coefficients](../../../../../../Topology/algebraic-topology/homology-cohomology/singular-cohomology-and-cup-products/singular-cohomology-coefficients.md)
- [Cup product](../../../../../../Topology/algebraic-topology/homology-cohomology/singular-cohomology-and-cup-products/cup-product.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Sources

- G. de Rham, *Sur l'analysis situs des variétés à $n$ dimensions*, J. Math. Pures Appl. (9) 10 (1931), 115–200.
- J. M. Lee, [*Introduction to Smooth Manifolds*](https://doi.org/10.1007/978-1-4419-9982-5), 2nd ed., Springer GTM 218, 2013, Ch. 18, Theorem 18.14, pp. 475–482.
- F. W. Warner, [*Foundations of Differentiable Manifolds and Lie Groups*](https://doi.org/10.1007/978-1-4757-1799-0), Springer GTM 94, 1983, Ch. 5, Theorem 5.36 and §5.45 (sheaf-theoretic proof and cup-product compatibility).
