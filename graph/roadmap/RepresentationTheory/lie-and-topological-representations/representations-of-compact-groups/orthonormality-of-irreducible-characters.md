# Orthonormality of irreducible characters on a compact group

Let $G$ be a compact Hausdorff topological group with its regular Borel Haar measure $\mu$
of total mass $1$, invariant under both left and right translations. Let $\rho$ and $\sigma$
be irreducible continuous representations of $G$ on finite-dimensional complex vector spaces
$V$ and $W$. Each space is nonzero and has no invariant subspaces other than zero and the
whole space. Write $\chi_\rho$ and $\chi_\sigma$ for their characters.

Then

$$
\int_G |\chi_\rho(g)|^2\,d\mu(g)=1.
$$

If no linear isomorphism $T\colon V\to W$ satisfies $T\rho(g)=\sigma(g)T$ for every $g\in G$,
then

$$
\int_G \overline{\chi_\rho(g)}\,\chi_\sigma(g)\,d\mu(g)=0.
$$

## Depends on

- [Topological group](../../../Topology/topological-groups/topological-group.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Hausdorff space](../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Transporting a measure along a function](../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md), for invariance under right translations
- [Regular measure](../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Finite-dimensional continuous complex representation](finite-dimensional-continuous-representation.md)
- [A submodule closed under the action](../../representations-of-groups/subrepresentations-and-invariant-submodules/a-module-closed-under-a-monoid-action.md)
- [Irreducible representations into $\mathrm{GL}_n(\mathbb{C})$](../groups-with-one-irreducible-representation-in-ea/is-irreducible-rep.md), in coordinates
- [Linear maps that commute with two actions](../../representations-of-groups/intertwining-maps-of-representations/linear-maps-that-commute-with-two-actions.md)
- [Character of a representation](../../finite-group-representations/characters-of-representations/representation-character.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md), for both the real and the complex integral

## Proof depends on

- [Unitarisability and complete reducibility for compact groups](unitarisability-and-complete-reducibility.md), for invariant inner products
- [Every finite-dimensional real or complex inner product space has an orthonormal basis](../../../Analysis/hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)
- [Continuity and compact support give integrability](../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-of-compactly-supported-continuous/continuity-and-compact-support-give-integrabilit.md)
- [Linear maps on finite-dimensional spaces are continuous](../../../Topology/topological-modules/linear-maps-on-finite-dimensional-spaces-are-continuous.md)
- [Passing a continuous linear map through a Bochner integral](../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md)
- [Invariance of the Bochner integral under left translation](../../../MeasureTheory/haar-measure/integration-against-invariant-measures/integral-mul-left-eq-self.md)
- [Intertwining maps as fixed vectors in a space of linear maps](../../representations-of-groups/intertwining-maps-as-fixed-vectors.md)
- [A nonzero intertwiner between irreducibles is bijective](../../representations-of-groups/schur-s-lemma-for-intertwining-maps/a-nonzero-intertwiner-between-irreducibles-is-bi.md)
- [Schur's lemma over an algebraically closed field](../../finite-group-representations/schur-s-lemma-and-multiplicities/schur-lemma-algebraically-closed.md), for endomorphisms over the complex group algebra
- [Trace of a product in either order](../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace-mul-comm.md)
- [Integral of a constant](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [Diagonal inner products sum to the trace](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/trace-in-an-orthonormal-basis/diagonal-inner-products-sum-to-the-trace.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)

## Related pages

- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Sources

- C. Teleman, [*Representation Theory*](https://math.berkeley.edu/~teleman/math/RepThry.pdf),
  Lent 2005 lecture notes, Definitions 1.9, 2.10 and 2.14, pp. 3 and 5 (isomorphism and
  irreducibility), Definition 8.3 and §8.9, pp. 17–18 (characters and pairing),
  Definition 19.1 and §19.3, pp. 43–44 (continuity, Haar probability measure and the
  replacement of finite averages by integrals), and Theorem 19.5, p. 44 (both integrals).
  The finite averaging argument is in Lemma 8.16 and the proof of Theorem 8.10, pp. 19–20,
  using Theorem 4.1 and Corollary 4.2, pp. 8–9.
