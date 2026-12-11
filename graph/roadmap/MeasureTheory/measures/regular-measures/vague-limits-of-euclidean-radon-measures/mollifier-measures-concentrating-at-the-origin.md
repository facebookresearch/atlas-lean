# Mollifier measures concentrating at the origin

In $\mathbb R^n$, $n\ge1$, let $\eta$ be the standard mollifier: on $|x|<1$ it is proportional to $\exp(-1/(1-|x|^2))$, off that ball it is zero, and its integral is one. Let $t_j>0$ tend to zero and define a positive Radon measure on Borel sets $A$ by

$$
\mu_j(A)=\int_A t_j^{-n}\eta(x/t_j)\,dx.
$$

Each $\mu_j$ gives zero mass to every Lebesgue-null set, but its vague limit does not: the limit is the unit point mass $\delta_0$ at the origin. In particular the limiting test integral is $f(0)$ for every real $f\in C_c(\mathbb R^n)$.

## Depends on

- [Vague convergence on compactly supported tests](vague-convergence-on-compactly-supported-tests.md)
- [Standard Friedrichs mollifier on Euclidean space](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md): the mass of a Borel set is the integral of the nonnegative density on it.
- [Borel σ-algebra](../../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Integral against a scalar point-mass measure](../../../signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-dirac.md): integration of a real compactly supported continuous test against the unit point mass gives its value at the origin.
- [Atomless measures have null singletons](../../atomless-measures/null-singleton-class.md): the origin is a null singleton for Euclidean Lebesgue measure.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§5.3, Example 5.13(1), pp. 131–132](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=134); [§3.5, Example 3.20, p. 73](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=76) specifies the standard mollifier. For evaluation of the convolution at the origin, see the [continuous compactly supported test case in the proof of Theorem 3.14, p. 68](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=71).
