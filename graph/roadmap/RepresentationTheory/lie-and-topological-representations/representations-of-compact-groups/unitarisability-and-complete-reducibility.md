# Unitarisability and complete reducibility for compact groups

Let $G$ be a compact Hausdorff topological group and $\rho\colon G\to\mathrm{GL}(V)$ a
continuous representation on a finite-dimensional complex vector space $V$. There is a
positive definite Hermitian inner product on $V$ for which

$$
\langle \rho(g)v,\rho(g)w\rangle=\langle v,w\rangle
\qquad(g\in G,\ v,w\in V).
$$

The representation is completely reducible: $V$ is a direct sum of irreducible
subrepresentations, with the empty sum allowed for $V=0$.

## Depends on

- [Topological group](../../../Topology/topological-groups/topological-group.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Hausdorff space](../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Finite-dimensional continuous complex representation](finite-dimensional-continuous-representation.md)
- [Unitary finite-dimensional representation](../../representations-of-groups/semisimple-representations/unitary-finite-dimensional-representation.md)
- [A submodule closed under the action](../../representations-of-groups/subrepresentations-and-invariant-submodules/a-module-closed-under-a-monoid-action.md)
- [Irreducible representations into $\mathrm{GL}_n(\mathbb{C})$](../groups-with-one-irreducible-representation-in-ea/is-irreducible-rep.md), in coordinates
- [Equivalence with modules over the group algebra](../../representations-of-groups/representations-as-modules-over-monoid-algebras/equivalence-with-the-module-category.md), to view the representation as a module
- [Decomposition into simple modules](../../../Algebra/modules/simple-and-semisimple-modules/decomposition.md), for complete reducibility

## Proof depends on

- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Regular measure](../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Existence of Haar measure](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-haar-measure-haar-measure.md), taking the whole group as the normalising set
- [Uniqueness of regular left-invariant measures up to a scalar](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md), for right invariance after normalisation
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md), for the complex-valued averaged form
- [Continuity and compact support give integrability](../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-of-compactly-supported-continuous/continuity-and-compact-support-give-integrabilit.md)
- [Finite-dimensional unitary representations are completely reducible](../../representations-of-groups/semisimple-representations/unitary-representation-completely-reducible.md)

## Expansion

For a positive definite Hermitian form $B$ and Haar probability measure $\mu$ on $G$,
verify that the form

$$
(v,w)\longmapsto\int_G B(\rho(g)v,\rho(g)w)\,d\mu(g)
$$

is invariant under every $\rho(h)$ and strictly positive on $(v,v)$ for $v\ne 0$.

## Related pages

- [Representations of compact groups are semisimple](compact-group-semisimple.md), for real representations.

## Sources

- C. Teleman, [*Representation Theory*](https://math.berkeley.edu/~teleman/math/RepThry.pdf),
  Lent 2005 lecture notes, Definitions 2.10, 2.12 and 2.14, p. 5 (decomposition),
  Definition 3.5 and Theorem 3.8, pp. 6–7 (unitary structure and reducibility),
  Theorem 3.10 and Remark 3.11, p. 7 (averaging and the checks left to the reader),
  Definition 19.1 and §19.3, pp. 43–44 (continuity and Haar measure),
  and Proposition 19.4, p. 44 (both conclusions).
