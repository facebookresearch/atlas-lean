# Weyl integration formula for SU(2)

Let $f$ be a [continuous](../../../../Topology/topological-spaces/continuous-map.md) function constant on conjugacy classes on [$\mathrm{SU}(2)$](../../../../GroupTheory/linear-groups/the-special-unitary-group-su-2/mem-special-unitary-group-fin-two-iff.md), and let $dg$ be the [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) on $\mathrm{SU}(2)$ normalized by $\int_{\mathrm{SU}(2)}1\,dg=1$. For $\phi\in\mathbb{R}$, write $f(\phi)$ for the value of $f$ at the diagonal matrix $\begin{pmatrix}e^{i\phi}&0\\0&e^{-i\phi}\end{pmatrix}$. Then

$$
\int_{\mathrm{SU}(2)}f(g)\,dg=\frac{1}{\pi}\int_{0}^{2\pi}f(\phi)\sin^{2}\phi\,d\phi.
$$

## Depends on

- [Characterization of $\mathrm{SU}(2)$](../../../../GroupTheory/linear-groups/the-special-unitary-group-su-2/mem-special-unitary-group-fin-two-iff.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

- [Uniqueness of regular left-invariant measures up to a scalar](../../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md)

## Expansion

- Prove that under the identification of SU(2) with the unit sphere of the quaternions, the normalised round surface measure is invariant under left and right multiplication (used without proof in Teleman, 2005, §20, before Theorem 20.9, p. 49).
- Prove that the conjugacy classes of $\mathrm{SU}(2)$ are the spheres of constant latitude in the unit sphere of the quaternions, and that the normalised volume of the slice between latitudes $\phi$ and $\phi+d\phi$ is $\frac{2}{\pi}\sin^{2}\phi\,d\phi$ (stated without proof in Teleman, 2005, proof of Theorem 20.9, p. 50).

## Sources

Source: C. Teleman, [*Representation Theory*](https://math.berkeley.edu/~teleman/math/RepThry.pdf), Lent 2005, §19.3, p. 43; Theorem 20.9, p. 49.
