# Poincaré inequality for partially fixed displacements

Let $\Omega\subset\mathbb R^3$ be a bounded connected open set with Lipschitz boundary. Fix a measurable set $\Gamma_D\subseteq\partial\Omega$ of positive surface area. Write $\gamma v$ for the componentwise trace of a displacement $v\in H^1(\Omega)^3$ and $\nabla v=(\partial_j v_i)_{i,j=1}^3$ for its weak gradient.

There is a constant $C_P>0$ depending only on $\Omega$ and $\Gamma_D$ such that every $v\in H^1(\Omega)^3$ with $\gamma v=0$ almost everywhere on $\Gamma_D$ satisfies

$$
\|v\|_{L^2(\Omega)}\le C_P\|\nabla v\|_{L^2(\Omega)}.
$$

The norms use Euclidean length for vectors and the Frobenius norm for matrices. No trace condition is imposed on the rest of the boundary.

## Depends on

- [Bounded Lipschitz domain](../../../Analysis/partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [Sobolev space $H^1$](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): $p=2$ for both vector and matrix fields.
- [Euclidean Hausdorff measure](../../../Geometry/euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/normalising-hausdorff-measure.md): surface area is the two-dimensional measure on the boundary.
- [Sobolev trace on bounded Lipschitz domains](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/sobolev-trace-inequality-on-lipschitz-domains.md): the bounded trace into $L^2(\partial\Omega)$.

## Proof depends on

- [Spatial mean](../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md): the constant part of each displacement component.
- [Bounded right inverse of the divergence](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/mixed-finite-elements-and-discrete-inf-sup/bounded-right-inverse-of-the-divergence-on-lipschitz-domains.md): a zero-boundary test field for the mean-zero part.
- [Test-function approximation in $H^1_0$](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md): integration by parts against that field.
- [Poincaré inequality with zero trace on the whole boundary](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/poincare-inequality-for-w1p0.md): the $L^2$ bound for the test field, not for the displacement.
- [Cauchy–Schwarz inequality](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the volume pairing with the weak gradient.

## Sources

- J.-L. Guermond, *Mathematical Theory of Finite Elements*, MATH 661 lecture notes, Texas A&M University, Fall 2025, [Chapter 53, §53.1, p. 392, and §53.2.1, (53.3) and the inequality immediately following it, p. 393](https://people.tamu.edu/~guermond/M661_FALL_2025/chap53.pdf#page=2); [Chapter 3, Theorem 3.10, p. 29, and Lemma 3.30, (3.13), with Example 3.31, p. 33](https://people.tamu.edu/~guermond/M661_FALL_2025/chap03.pdf#page=5), for the trace and the boundary-mean condition.
