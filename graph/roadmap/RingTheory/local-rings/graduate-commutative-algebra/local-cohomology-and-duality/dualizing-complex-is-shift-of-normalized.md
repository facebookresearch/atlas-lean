# Every dualizing complex of a local ring is a shift of a normalized one

Let $A$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
and a [local ring](../../local-rings-and-residue-fields/local-ring.md), and let
$K$ be a [dualizing complex](dualizing-complex.md) for $A$.
There exist a [normalized dualizing complex](dualizing-complex.md)
$\omega_A^\bullet$ for $A$ and an integer $n \in \mathbf Z$ such that
$K \cong \omega_A^\bullet[n]$ in the [derived category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md) $D(A)$.

## Expansion

- Define derived Hom over a ring.
- Define invertible objects of the derived category (Stacks, Tag 0B8H).
- Prove that for a Noetherian ring $A$ with dualizing complex $\omega_A^\bullet$ and a maximal ideal $\mathfrak m$ with $\kappa = A/\mathfrak m$, $R\operatorname{Hom}_A(\kappa, \omega_A^\bullet) \cong \kappa[n]$ for some $n \in \mathbf Z$ (Stacks, Tag 0A7L).
- Prove that if $A$ and $B$ are Noetherian rings, $A \to B$ is an onto ring homomorphism and $D$ is a dualizing complex over $A$, then the complex of $B$-modules $R\operatorname{Hom}_A(B, D)$ is dualizing over $B$ (Stacks, Tag 0A7I).
- Prove that every invertible object of $D(A)$ for a local ring $A$ is isomorphic to $A[n]$ for some $n \in \mathbf Z$ (Stacks, Tag 0FNT).

## Depends on

- [The derived category of an abelian category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Dualizing complex of a Noetherian ring](dualizing-complex.md)

## Proof depends on

- [Two dualizing complexes differ by an invertible derived object](dualizing-complexes-differ-by-invertible-object.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.16 (Dualizing complexes over local rings), <https://stacks.math.columbia.edu/tag/0A7M>.
- The Stacks Project, version a04446e (28 July 2026), Section 47.15 (Dualizing complexes), <https://stacks.math.columbia.edu/tag/0A7L>.
- The Stacks Project, version a04446e (28 July 2026), More on Algebra, characterization of invertible objects in the derived category, <https://stacks.math.columbia.edu/tag/0FNT>.
- The Stacks Project, version a04446e (28 July 2026), Categories, definition of an invertible object, <https://stacks.math.columbia.edu/tag/0B8H>.
