# Dualizing complex of a Noetherian ring

Let $A$ be a Noetherian ring. A *dualizing complex* for $A$ is a complex $\omega_A^\bullet$ of
$A$-modules such that

1. $\omega_A^\bullet$ has finite injective dimension: it is quasi-isomorphic to a bounded complex
   of injective $A$-modules;
2. every cohomology module $H^i(\omega_A^\bullet)$ is a finitely generated $A$-module;
3. the natural map $A \to R\operatorname{Hom}_A(\omega_A^\bullet, \omega_A^\bullet)$ is a
   quasi-isomorphism.

When $(A, \mathfrak m, \kappa)$ is local, a dualizing complex is *normalized* if
$R\operatorname{Hom}_A(\kappa, \omega_A^\bullet) \cong \kappa[0]$, where $\kappa$ is the residue field. The
*dualizing module* of a Noetherian local ring with a normalized dualizing complex
$\omega_A^\bullet$ is $\omega_A = H^{-\dim A}(\omega_A^\bullet)$.

## Expansion

The prerequisite [Derived Hom](derived-hom.md) requires definitions of the derived tensor product,
K-injective complexes and Hom complexes, and the source steps named in its Expansion. Complete that
prerequisite from settled sources. The claims in Remarks require the results of Stacks Section 47.16
and Lemma 47.22.4.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Injective module](injective-module.md)
- [The derived category of an abelian category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md)
- [Derived Hom](derived-hom.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Krull dimension of a commutative semiring](../../krull-dimension/krull-dimension.md)
- [Residue field of a local ring](../../local-rings-and-residue-fields/residue-field-local-ring.md)

## Proof depends on

- The Stacks Project, version a04446e (28 July 2026), Definition 47.15.1, Sections 47.16 and 47.19,
  and Definition 15.71.1, for the defining conditions.
- The Stacks Project, version a04446e (28 July 2026), Section 47.16 and Lemma 47.22.4, for the claims
  in Remarks.

## Remarks

- A normalized dualizing complex is unique up to isomorphism, and every dualizing complex of a Noetherian local
  ring is a shift of a normalized one (Stacks Section 47.16).
- Every complete Noetherian local ring has a dualizing complex (Stacks Lemma 47.22.4), and so a normalized one.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.15 (Dualizing complexes), Definition 47.15.1, <https://stacks.math.columbia.edu/tag/0A7A>.
- The Stacks Project, version a04446e (28 July 2026), Section 47.16 (Dualizing complexes over local rings), <https://stacks.math.columbia.edu/tag/0A7M>.
- The Stacks Project, version a04446e (28 July 2026), Section 47.19 (Dualizing modules), <https://stacks.math.columbia.edu/tag/0DW3>.
- The Stacks Project, version a04446e (28 July 2026), Section 47.22 (The ubiquity of dualizing complexes), Lemma 47.22.4,
  <https://stacks.math.columbia.edu/tag/0DWB>.
- The Stacks Project, version a04446e (28 July 2026), Section 15.71 (Injective dimension), Definition 15.71.1, <https://stacks.math.columbia.edu/tag/0A5R>.
