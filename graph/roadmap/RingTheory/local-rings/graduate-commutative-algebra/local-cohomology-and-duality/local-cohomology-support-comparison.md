# Local cohomology and cohomology with support over a Noetherian ring

Let $A$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md),
let $I \subseteq A$ be an ideal, and put $Z = V(I)$. For every $A$-module $M$ and every
nonnegative integer $i$, the natural comparison map

$$
H^i_I(M) \longrightarrow H^i_Z(M)
$$

is an isomorphism, where [$H^i_I(M)$](local-cohomology.md) is local cohomology and
$H^i_Z(M)$ is cohomology with support in $Z$.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local cohomology of a module](local-cohomology.md)

## Proof depends on

- The omitted formal reduction to the adjunction isomorphism in Stacks Lemma 47.10.1(1).
- Injectivity of the $I$-power-torsion submodule of an injective module (Dualizing Complexes).
- The derived-functor spectral sequence for a complex (Derived Categories).
- The expression of local cohomology as a colimit of Ext groups (Dualizing Complexes).
- The comparison of quotient-module and Koszul-complex pro-objects (More on Algebra).
- Derived Hom out of a complex of projective modules (More on Algebra).
- The truncation argument for unbounded complexes in the proof of Stacks Lemma 47.10.1.

## Expansion

Give the formal argument omitted at the beginning of the proof of Stacks Lemma 47.10.1.
Establish the cited injectivity result, derived-functor spectral sequence, colimit-of-Ext
formula, comparison of pro-objects, and computation of derived Hom from projective
complexes. Complete the bounded-below and unbounded-complex arguments for the adjunction
isomorphism and the comparison of the derived functors in Lemma 47.10.1(3).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.10 (Local cohomology for Noetherian rings), Lemma 47.10.1(3) and its proof, <https://stacks.math.columbia.edu/tag/0BJD>.
