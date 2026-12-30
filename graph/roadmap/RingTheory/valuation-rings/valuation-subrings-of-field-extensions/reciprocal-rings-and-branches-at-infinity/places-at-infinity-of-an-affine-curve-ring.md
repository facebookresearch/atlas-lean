# Places at infinity of the coordinate ring of an affine curve

Let $k$ be algebraically closed, let $D$ be an integral domain of Krull dimension one that is finitely generated as a $k$-algebra, and let $F$ be its field of fractions. A [place](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/place.md) $v$ of $F$ over $k$, with valuation ring $\mathcal O_v$ and [order](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/ord.md) $\operatorname{ord}_v$, is **at infinity** for $D$ if $D\not\subseteq\mathcal O_v$.

The set of the places at infinity for $D$ is finite and not empty, and every $f\in D$ that is not in $k$ has a pole at some place at infinity.

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Finitely generated algebra](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md)
- [Krull dimension of a commutative semiring](../../../local-rings/krull-dimension/krull-dimension.md)
- [Fraction classes of an integral domain form a field](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Places of a field over a subfield](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/place.md)
- [Order of an element at a place](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/ord.md)

## Proof depends on

- [Krull dimension equals transcendence degree](../../../local-rings/units-residues-dimension-and-depth-of-local-ring/ring-krull-dim-eq-to-enat-trdeg-of-finit.md)
- [Valuation rings of one-variable function fields are PIDs](../../is-principal-ideal-ring-of-finite-dimens.md)
- The integral closure of a subring of a field is the intersection of the valuation rings of the field that contain it (Mathlib, `iInf_valuationSubring_superset`), for the poles of a nonconstant element.
- [Finitely many poles](../../../../AlgebraicGeometry/arithmetic-geometry/faltings-s-theorem/finite-set-of-place-not-mem.md)

## Expansion

A good expansion finds a pole of a nonconstant function among the valuation rings of $F$ that contain $k$: their intersection is the integral closure of $k$ in $F$.

## Sources

- Dario Spirito, [*The reciprocal complement of a curve*](https://doi.org/10.1007/s10231-025-01617-5), *Annali di Matematica Pura ed Applicata* (4) **205** (2026), no. 2, 683–688, with locators for [arXiv:2501.10094v1](https://arxiv.org/abs/2501.10094v1), pp. 1–3, for the rings, the valuations and the role of the points at infinity only.

The statement in this form and its proof are derived here.
