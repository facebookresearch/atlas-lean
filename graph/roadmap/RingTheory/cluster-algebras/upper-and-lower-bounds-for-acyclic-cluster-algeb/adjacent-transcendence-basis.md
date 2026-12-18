# An adjacent cluster is a transcendence basis

Let $\Sigma$ be a BFZ seed of rank $n\ge 1$ with cluster $\mathbf x=(x_1,\ldots,x_n)$, coefficient ring $D=\mathbb Z[\mathbb P]$ for a torsion-free abelian group $\mathbb P$, and ambient field $\mathcal F$. Put $K=\operatorname{Frac}(D)$. For $1\le j\le n$ let $P_j$ be the exchange polynomial in direction $j$.

Replacing $x_j$ by $x'_j=P_j(\mathbf x)/x_j$ and leaving the other entries fixed gives a transcendence basis $\mathbf x^{(j)}$ of $\mathcal F$ over $K$.

## Depends on

- [One-step cluster exchanges over a coefficient group ring](one-step-exchanges.md)
- [Transcendence basis](../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-basis.md)
- [The integer group ring of a torsion-free abelian group is a domain](../../../GroupTheory/group-rings/integral-group-ring-of-a-torsion-free-abelian-group.md)

## Proof depends on

- [The integer group ring of a torsion-free abelian group is a domain](../../../GroupTheory/group-rings/integral-group-ring-of-a-torsion-free-abelian-group.md) and [the fraction field embedding](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/embedding-in-the-fraction-field.md), for $D\subseteq K$.
- [One-step exchanges](one-step-exchanges.md): $b_{jj}=0$, so $P_j$ uses only the unchanged variables. Its two monomials have positive group-basis coefficients, with no cancellation even when they coincide.
- [Algebraic independence](../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-family.md), for nonvanishing of the evaluated $P_j$, and [Every entry of an algebraically independent family is nonzero](../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/independent-coordinates-are-nonzero.md) for $x_j\ne 0$. Thus $x'_j\ne 0$ and $x_j=P_j(\mathbf x)/x'_j$ gives equality of the two generated subfields.
- [Algebraicity over a domain and its fraction field](../../integral-extensions/algebraicity-over-a-fraction-field.md): for the new tuple $\mathbf y=\mathbf x^{(j)}$, $K(\mathbf y)$ is the fraction field of $S=K[\mathbf y]$. The ambient field is algebraic over that common subfield by the initial basis property. Clearing the finitely many denominators in a nonzero annihilating polynomial gives a nonzero polynomial over $S$ for the same element.
- [Transcendence degree](../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-degree.md), equal to $n$ by the initial basis, and [A finite family criterion for a transcendence basis](../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/finite-family-basis-criterion.md), applied over $K$ to the $n$ entries of $\mathbf y$ using algebraicity over $S$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`IntermediateField.algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IntermediateField/Adjoin/Algebra.lean#L61 "IntermediateField.algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin") for the fraction field of the generated subalgebra, and [`IsFractionRing.isAlgebraic_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integral.lean#L146 "IsFractionRing.isAlgebraic_iff") for clearing denominators.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/TranscendenceBasis.lean#L487 "Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite") for the finite family criterion.

- A. Berenstein, S. Fomin and A. Zelevinsky, [*Cluster algebras III: Upper bounds and double Bruhat cells*](https://arxiv.org/pdf/math/0305434v3), *Duke Mathematical Journal* **126** (2005), 1–52. Locations in arXiv:math/0305434v3 (21 January 2004): §1.1, pp. 2–3, (1.1)–(1.3) and the assertion immediately after (1.3).
