# Local Clebsch representation of velocity

Let $u$ be a smooth velocity field on an open subset of $\mathbb R^3$ at a fixed time, and put $\omega=\nabla\times u$. Work in a regular patch of vortex lines: $\omega$ is nonzero there and its integral curves are locally given by two smooth first integrals $\alpha,\beta$. Thus

$$
\omega\cdot\nabla\alpha=\omega\cdot\nabla\beta=0,
\qquad \nabla\alpha\times\nabla\beta\ne 0 .
$$

Near each point of the patch there are smooth real functions $\phi,\lambda,\mu$, with $\lambda$ and $\mu$ functions of $\alpha,\beta$, giving the Clebsch representation

$$
u=-\nabla\phi+\lambda\nabla\mu,\qquad
\omega=\nabla\lambda\times\nabla\mu .
$$

## Depends on

- [Spatial gradient](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/space-grad.md)
- [Euclidean curl](euclidean-curl.md)
- [Vorticity](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/vorticity.md)

## Proof depends on

- [Spatial divergence](../../thermodynamics-and-heat-transfer/linear-irreversible-transport-and-onsager/entropy-divergence.md)
- [Constancy from a zero derivative on a closed interval](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)
- [Symmetry of mixed partial derivatives](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Smoothness of fixed-interval integrals](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/smoothness-of-fixed-interval-integrals.md)
- [Constant rank theorem](../../../Analysis/calculus-in-normed-spaces/constant-rank-theorem.md)
- [Local primitives of closed forms](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/local-primitives-of-closed-forms.md)

## Remarks

The source's claims beyond the statement above. In the factorisation $\omega=P\,\nabla\alpha\times\nabla\beta$, Lamb uses $\nabla\cdot\omega=0$ to obtain $P=f(\alpha,\beta)$ locally. The change of labels can then be made in infinitely many ways by prescribing its Jacobian $\partial(\lambda,\mu)/\partial(\alpha,\beta)=f(\alpha,\beta)$ (Art. 167 (5)–(7), p. 248).

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 145 (1)–(2), p. 202; Art. 167 (1)–(7), p. 248.
