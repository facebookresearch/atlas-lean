# Pulling the Serre cross pairing back along a filtered diagonal

Let $p\colon X\to B$ be a Hurewicz fibration over a path-connected CW complex with a chosen vertex and nonempty fibre $F$ there. Use integral cohomology. Let $D\colon X\to X\times X$ be obtained by lifting a homotopy of the base diagonal to a cellular approximation, fixed at the vertex, starting at the diagonal of $X$. Write $\mu_r$ for the external pairing of the cohomological Serre spectral sequences of two copies of $p$ into that of $p\times p$.

The composites $D_r^*\mu_r$, where $D_r^*$ is the induced pullback, pair the sequence of $p$ with itself. On the second page the product on bidegrees $(s,t)$ and $(u,v)$ is $(-1)^{tu}$ times

$$
H^s(B;\mathcal H^t(F))\times H^u(B;\mathcal H^v(F))
\longrightarrow H^{s+u}(B;\mathcal H^{t+v}(F)),
$$

the base cup product with the local systems of fibre cohomology paired by the fibre cup product. This second-page pairing is independent of the choices, and the pairing converges to the cup product on $H^*(X;\mathbb Z)$.

## Depends on

- [Hurewicz fibration](hurewicz-fibration.md)
- [A filtered diagonal for a Hurewicz fibration](filtered-diagonal-for-a-hurewicz-fibration.md)
- [Relative cross products for two filtered fibrations](relative-cross-products-for-two-fibrations.md)
- [Cohomological Serre spectral sequence](cohomological-serre-spectral-sequence.md)
- [Cohomology with local coefficients](../homology-cohomology/cohomology-with-local-coefficients.md)
- [Cup product](../homology-cohomology/cup-product.md)

## Proof depends on

- [Graded commutativity of cup products](../homology-cohomology/cup-product-graded-commutativity.md)

## Sources

- John Rognes, [*Spectral Sequences*](https://www.mn.uio.no/math/personer/vit/rognes/kurs/mat9580v21/spseq.pdf), MAT9580, University of Oslo, Spring 2021, Proposition 6.4.4 and Lemma 6.4.5, p. 134, and Propositions 6.4.7–6.4.8 and Theorem 6.4.9, pp. 135–136.
