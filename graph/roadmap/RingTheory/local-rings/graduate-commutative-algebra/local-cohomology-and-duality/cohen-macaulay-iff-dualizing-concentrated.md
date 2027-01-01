# Cohen–Macaulayness and concentration of a normalized dualizing complex

Let $A$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
and a [local ring](../../local-rings-and-residue-fields/local-ring.md), with [maximal ideal](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
$\mathfrak m$ and [residue field](../../local-rings-and-residue-fields/residue-field-local-ring.md)
$\kappa$. Let $\omega_A^\bullet$ be a
[normalized dualizing complex](dualizing-complex.md), and let
$\omega_A = H^{-\dim(A)}(\omega_A^\bullet)$ be its [dualizing module](dualizing-complex.md),
where $\dim(A)$ is the [Krull dimension](../../krull-dimension/krull-dimension.md) of $A$.
The following are equivalent:

1. $A$ is a [Cohen–Macaulay local ring](../../depth-and-regular-sequences/cohen-macaulay-local-ring.md).
2. The cohomology of $\omega_A^\bullet$ is concentrated in a single degree.
3. $\omega_A^\bullet \cong \omega_A[\dim(A)]$ in the [derived category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md) $D(A)$.

## Expansion

- Define the cohomology modules of a complex of $A$-modules (Stacks, Tag 010V).
- Prove that for a Cohen–Macaulay finite module $M$ over a Noetherian local ring $A$ with normalized dualizing complex $\omega_A^\bullet$, $\operatorname{Ext}^{-i}_A(M, \omega_A^\bullet) = 0$ for $i \neq \dim(\operatorname{Supp}(M))$ (Stacks, Tag 0B5A).

## Depends on

- [Maximal ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
- [The derived category of an abelian category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../local-rings-and-residue-fields/residue-field-local-ring.md)
- [Dualizing complex of a Noetherian ring](dualizing-complex.md)
- [Krull dimension of a commutative semiring](../../krull-dimension/krull-dimension.md)
- [Cohen–Macaulay local ring](../../depth-and-regular-sequences/cohen-macaulay-local-ring.md)

## Proof depends on

None.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.20 (Cohen-Macaulay rings), Lemma 47.20.2, <https://stacks.math.columbia.edu/tag/0AWS>.
- The Stacks Project, version a04446e (28 July 2026), Section 47.16 (Dualizing complexes over local rings), Tag 0B5A, <https://stacks.math.columbia.edu/tag/0B5A>.
