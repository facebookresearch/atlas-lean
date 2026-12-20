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
- [Regular measure](../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Finite-dimensional continuous complex representation](finite-dimensional-continuous-representation.md)
- [A submodule closed under the action](../../representations-of-groups/subrepresentations-and-invariant-submodules/a-module-closed-under-a-monoid-action.md)
- [Irreducible representations into $\mathrm{GL}_n(\mathbb{C})$](../groups-with-one-irreducible-representation-in-ea/is-irreducible-rep.md), in coordinates
- [Linear maps that commute with two actions](../../representations-of-groups/intertwining-maps-of-representations/linear-maps-that-commute-with-two-actions.md)
- [Character of a representation](../../finite-group-representations/characters-of-representations/representation-character.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md), for the complex-valued integral

## Proof depends on

- [Unitarisability and complete reducibility for compact groups](unitarisability-and-complete-reducibility.md), for invariant inner products
- [Every finite-dimensional real or complex inner product space has an orthonormal basis](../../../Analysis/hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)
- [Continuity and compact support give integrability](../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-of-compactly-supported-continuous/continuity-and-compact-support-give-integrabilit.md)
- [A nonzero intertwiner between irreducibles is bijective](../../representations-of-groups/schur-s-lemma-for-intertwining-maps/a-nonzero-intertwiner-between-irreducibles-is-bi.md)
- [Schur's lemma over an algebraically closed field](../../finite-group-representations/schur-s-lemma-and-multiplicities/schur-lemma-algebraically-closed.md), for endomorphisms over the complex group algebra

## Expansion

Supply the integral version of the averaging argument in Lemma 8.16 for irreducibles:
for a linear map $A\colon V\to W$, show that the entrywise Haar average of
$\sigma(g)A\rho(g)^{-1}$ intertwines the actions. Establish its vanishing for non-isomorphic
representations and its value $\operatorname{tr}(A)\,\mathrm{id}_V/\dim V$ for $\sigma=\rho$.
Carry out the passage from these averages of rank-one maps to the two character integrals.

## Sources

- C. Teleman, [*Representation Theory*](https://math.berkeley.edu/~teleman/math/RepThry.pdf),
  Lent 2005 lecture notes, Definitions 1.9, 2.10 and 2.14, pp. 3 and 5 (isomorphism and
  irreducibility), Definition 8.3 and §8.9, pp. 17–18 (characters and pairing),
  Definition 19.1 and §19.3, pp. 43–44 (continuity, Haar probability measure and the
  replacement of finite averages by integrals), and Theorem 19.5, p. 44 (both integrals).
  The finite averaging argument is in Lemma 8.16 and the proof of Theorem 8.10, pp. 19–20,
  using Theorem 4.1 and Corollary 4.2, pp. 8–9.
