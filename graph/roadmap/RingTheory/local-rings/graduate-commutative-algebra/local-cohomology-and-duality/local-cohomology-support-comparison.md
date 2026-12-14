# Local cohomology and cohomology with support over a Noetherian ring

Let $A$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md),
let $I \subseteq A$ be an ideal, and put $Z = V(I)$. For every $A$-module $M$ and every
nonnegative integer $i$, the natural comparison map from [local cohomology](local-cohomology.md) to cohomology with support in $Z$

$$
H^i_I(M) \longrightarrow H^i_Z(M)
$$

is an isomorphism.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local cohomology of a module](local-cohomology.md)

## Expansion

Proof inputs:
- Define cohomology with support in $Z$, $H^i_Z(M)$, for an $A$-module $M$, and the natural map $H^i_I(M) \to H^i_Z(M)$ (Stacks Section 47.10).
- Prove that the $I$-power-torsion submodule of an injective $A$-module is injective, and that $H^i_I(M)$ is the colimit of $\operatorname{Ext}^i_A(A/I^n, M)$ (Stacks, Dualizing Complexes).
- Prove the adjunction isomorphism and the comparison of derived functors of Stacks Lemma 47.10.1, for bounded below and for unbounded complexes, including the formal reduction its proof omits.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.10 (Local cohomology for Noetherian rings), Lemma 47.10.1(3) and its proof, <https://stacks.math.columbia.edu/tag/0BJD>.
