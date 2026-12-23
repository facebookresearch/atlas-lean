# Korn’s inequality with a displacement term

Let $\Omega\subset\mathbb R^3$ be a bounded connected open set with Lipschitz boundary. For $v\in H^1(\Omega)^3$ let $\nabla v=(\partial_j v_i)_{i,j=1}^3$ be the weak gradient and let $\varepsilon(v)=(\nabla v+(\nabla v)^{\mathsf T})/2$ be its symmetric part.

There is a constant $C>0$ depending only on $\Omega$ such that every such $v$, without any boundary condition, satisfies

$$
\|\nabla v\|_{L^2(\Omega)}\le C\bigl(\|\varepsilon(v)\|_{L^2(\Omega)}+\|v\|_{L^2(\Omega)}\bigr).
$$

The pointwise norms are Euclidean for displacements and Frobenius for matrices.

## Depends on

- [Bounded Lipschitz domain](../../../Analysis/partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [Sobolev space $H^1$](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Small strain tensor](cauchy-stress-small-strain-and-mohr-s-circle/small-strain.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): $p=2$ for both vector and matrix fields.

## Proof depends on

- [Weak partial derivatives](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md) and [commutation of mixed partials](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): the second-derivative identity for strain, tested on smooth compactly supported functions.
- [Spatial mean](../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md) and [bounded right inverse of the divergence](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/mixed-finite-elements-and-discrete-inf-sup/bounded-right-inverse-of-the-divergence-on-lipschitz-domains.md): the mean-zero part of each gradient entry.
- [Test-function approximation in $H^1_0$](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md): testing with the divergence lift.
- [Friedrichs mollifier](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md): a smooth test function of integral one supported inside $\Omega$ for the constant part.
- [Cauchy–Schwarz inequality](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the $L^2$ pairings.

## Sources

- Long Chen, [*Variational Formulation of Linear Elasticity*](https://webapps.math.uci.edu/~chenlong/226/elasticityweakform.pdf#page=4), University of California, Irvine, lecture notes dated 23 March 2024, §1.2, pp. 3–4, identity (11) for smooth fields and Theorem 1.4, (12), for the inequality.
