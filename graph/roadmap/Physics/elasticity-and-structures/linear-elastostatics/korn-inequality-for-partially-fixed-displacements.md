# Korn’s inequality for partially fixed displacements

Let $\Omega\subset\mathbb R^3$ be a bounded connected open set with Lipschitz boundary, and let $\Gamma_D\subseteq\partial\Omega$ be measurable with positive surface area. With $\gamma$ denoting the componentwise boundary trace, set

$$
V=\{v\in H^1(\Omega)^3:\gamma v=0\text{ almost everywhere on }\Gamma_D\}.
$$

For $v\in V$ write $\nabla v=(\partial_j v_i)_{i,j=1}^3$ for the weak gradient and $\varepsilon(v)=(\nabla v+(\nabla v)^{\mathsf T})/2$ for the small strain. There is a constant $C_K>0$ depending only on $\Omega$ and $\Gamma_D$ such that

$$
\|\nabla v\|_{L^2(\Omega)}\le C_K\|\varepsilon(v)\|_{L^2(\Omega)}
\qquad\text{for every }v\in V.
$$

Both norms use the Frobenius norm of a matrix. The boundary condition fixes all three displacement components on $\Gamma_D$.

## Depends on

- [Bounded Lipschitz domain](../../../Analysis/partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [Sobolev space $H^1$](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Small strain tensor](cauchy-stress-small-strain-and-mohr-s-circle/small-strain.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): $p=2$ for the two matrix fields.
- [Euclidean Hausdorff measure](../../../Geometry/euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/normalising-hausdorff-measure.md): two-dimensional surface area.
- [Sobolev trace on bounded Lipschitz domains](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/sobolev-trace-inequality-on-lipschitz-domains.md): the trace in $L^2(\partial\Omega)$.

## Proof depends on

- [Poincaré inequality for partially fixed displacements](poincare-inequality-for-partially-fixed-displacements.md): the displacement bound for fields with unit gradient norm.
- [Sobolev extension on Lipschitz domains](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/stein-universal-sobolev-extension.md) and [Rellich compactness on bounded extension domains](../../../Analysis/function-spaces/rellich-kondrachov-theorem/sobolev-embeddings-on-extension-domains/rellich-compactness-on-bounded-extension-domains.md): compactness in $L^2(\Omega)^3$.
- [Korn’s inequality with a displacement term](korn-inequality-with-a-displacement-term.md) and [Sobolev completeness](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): convergence in $H^1(\Omega)^3$ for a subsequence with strains tending to zero.
- [Commutation of mixed partials](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md) on test functions and [the bounded right inverse of the divergence](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/mixed-finite-elements-and-discrete-inf-sup/bounded-right-inverse-of-the-divergence-on-lipschitz-domains.md): constancy of each gradient entry for a field of zero strain.
- [Hausdorff dimension](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/hausdorff-dimension/dimension-as-a-critical-exponent.md): the surface-nullity of a line in the rigid-displacement case.

## Sources

- J.-L. Guermond, *Mathematical Theory of Finite Elements*, MATH 661 lecture notes, Texas A&M University, Fall 2025, [Chapter 53, §53.1, (53.2) and the boundary partition, p. 392; §53.2.1, (53.3), p. 393; §53.2.2, the Korn bound immediately before (53.7), p. 395](https://people.tamu.edu/~guermond/M661_FALL_2025/chap53.pdf#page=5).
- Long Chen, [*Variational Formulation of Linear Elasticity*](https://webapps.math.uci.edu/~chenlong/226/elasticityweakform.pdf#page=4), University of California, Irvine, 23 March 2024, §1, p. 1, and §1.2, pp. 2–4, Lemma 1.5, (13), for the compactness argument with a closed Dirichlet part.
- Mathlib, *Hausdorff dimension*, [dimension of the real line](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDimension.lean#L496-L497), [dimension bound for a Lipschitz range](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDimension.lean#L351-L352) and [vanishing of Hausdorff measure above the dimension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDimension.lean#L131-L135).
