# Every dualizing complex of a local ring is a shift of a normalized one

Let $A$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
and a [local ring](../../local-rings-and-residue-fields/local-ring.md), and let
$K$ be a [dualizing complex](dualizing-complex.md) for $A$.
There exist a [normalized dualizing complex](dualizing-complex.md)
$\omega_A^\bullet$ for $A$ and an integer $n \in \mathbf Z$ such that
$K \cong \omega_A^\bullet[n]$ in the [derived category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md) $D(A)$.

## Expansion

- Add the derived category of a ring, its shifts and derived Hom, as used in Stacks Tags 0A7L and 0A7M.
- Add invertible objects of the derived category (Stacks Tag 0B8H).
- State and prove that derived Hom from the residue field into a dualizing complex is a shift of the residue field (Stacks Tag 0A7L), including the dualizing-quotient lemma cited in its proof.
- Prove the local-ring consequence of Stacks Tag 0FNT that an invertible object of $D(A)$ is isomorphic to a shift of $A[0]$.

## Depends on

- [The derived category of an abelian category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Dualizing complex of a Noetherian ring](dualizing-complex.md)

## Proof depends on

- [Two dualizing complexes differ by an invertible derived object](dualizing-complexes-differ-by-invertible-object.md)
- Stacks Tag 0A7L: derived Hom from the residue field into a dualizing complex is a shift of the residue field.
- Stacks Tag 0FNT: the characterization of invertible objects of the derived category, applied over a local ring.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.16 (Dualizing complexes over local rings), <https://stacks.math.columbia.edu/tag/0A7M>.
- The Stacks Project, version a04446e (28 July 2026), Section 47.15 (Dualizing complexes), <https://stacks.math.columbia.edu/tag/0A7L>.
- The Stacks Project, version a04446e (28 July 2026), More on Algebra, characterization of invertible objects in the derived category, <https://stacks.math.columbia.edu/tag/0FNT>.
- The Stacks Project, version a04446e (28 July 2026), Categories, definition of an invertible object, <https://stacks.math.columbia.edu/tag/0B8H>.
