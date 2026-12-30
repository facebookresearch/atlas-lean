# Character criterion for irreducibility on a compact group

Let $G$ be a compact Hausdorff topological group. Use its regular Borel Haar measure $\mu$,
invariant under left and right translations and normalised by $\mu(G)=1$. Let
$\rho\colon G\to\mathrm{GL}(V)$ be a continuous representation on a finite-dimensional
complex vector space $V$, with character $\chi(g)=\operatorname{tr}(\rho(g))$.

Then $\rho$ is irreducible if and only if

$$
\int_G |\chi(g)|^2\,d\mu(g)=1.
$$

Here irreducibility requires $V\ne 0$ and means that the only subspaces of $V$ preserved
by every $\rho(g)$ are $0$ and $V$.

## Depends on

- [Topological group](../../../Topology/topological-groups/topological-group.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Hausdorff space](../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Regular measure](../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Finite-dimensional continuous complex representation](finite-dimensional-continuous-representation.md)
- [Character of a representation](../../finite-group-representations/characters-of-representations/representation-character.md)
- [A submodule closed under the action](../../representations-of-groups/subrepresentations-and-invariant-submodules/a-module-closed-under-a-monoid-action.md)
- [Irreducible representations into $\mathrm{GL}_n(\mathbb{C})$](../groups-with-one-irreducible-representation-in-ea/is-irreducible-rep.md), in coordinates
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Unitarisability and complete reducibility for compact groups](unitarisability-and-complete-reducibility.md), for decomposition into irreducibles
- [Orthonormality of irreducible characters on a compact group](orthonormality-of-irreducible-characters.md)
- [Trace splits along a surjective intertwining map](../../../LinearAlgebra/linear-maps-and-duality/trace-on-invariant-subspaces/trace-eq-trace-restrict-ker-add-of-surje.md), for additivity of characters on direct sums; `CharacterTheory.character_prod` states it for two summands
- [Trace and determinant are invariant under semiconjugacy](../../../LinearAlgebra/linear-maps-and-duality/similarity-invariants-of-linear-maps/trace-and-determinant/trace-eq-and-det-eq-of-semiconj.md), for invariance of characters under isomorphism, which is also Mathlib's `Representation.char_iso`
- [Linear maps on finite-dimensional spaces are continuous](../../../Topology/topological-modules/linear-maps-on-finite-dimensional-spaces-are-continuous.md), for continuity of subrepresentations and characters
- [Continuity and compact support give integrability](../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-of-compactly-supported-continuous/continuity-and-compact-support-give-integrabilit.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md), for complex-valued integrands
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)

## Related pages

- [Unitary representations of locally compact groups and representations of compact groups](../unitary-representations-and-representations-of-compact-groups.md)
- [Existence of Haar measure](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-haar-measure-haar-measure.md)
- [Uniqueness of regular left-invariant measures up to a scalar](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md)
- [Character criterion for irreducibility](../../finite-group-representations/characters-of-representations/irreducible-iff-class-inner-product-self.md), for finite groups

## Sources

- C. Teleman, [*Representation Theory*](https://math.berkeley.edu/~teleman/math/RepThry.pdf),
  Lent 2005 lecture notes, Definitions 2.10 and 2.14, p. 5 (invariant subspaces and
  irreducibility), Definition 8.3 and Theorem 8.4(4), pp. 17–18 (trace and additivity),
  §8.9 and Corollary 8.15, pp. 18–19 (finite pairing and multiplicity argument),
  Definition 19.1 and §19.3, pp. 43–44 (continuity and normalised Haar integration),
  Proposition 19.4 and Theorem 19.5, p. 44 (proof inputs), and Corollary 19.6, p. 44
  (the criterion).
