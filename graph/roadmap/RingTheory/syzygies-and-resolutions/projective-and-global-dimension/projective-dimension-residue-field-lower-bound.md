# Lower bound on the projective dimension of the residue field

Let $R$ be a [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md) that is also a [local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md), let $\mathfrak m$ denote its unique [maximal ideal](../../commutative-rings/prime-ideals-and-radicals/maximal-ideal.md), and regard its [residue field](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md) $\kappa = R/\mathfrak m$ as an $R$-[module](../../../Algebra/modules/module.md). The number $\dim_\kappa \mathfrak m/\mathfrak m^2$ is a lower bound for the [projective dimension](projective-dimension.md) of this module: $\operatorname{pd}_R \kappa \ge \dim_\kappa \mathfrak m/\mathfrak m^2$.

## Depends on

- [Module over a semiring](../../../Algebra/modules/module.md)
- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Projective dimension of an object](projective-dimension.md)
- [Maximal ideal of a commutative ring](../../commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)

## Proof depends on

- [Nakayama's lemma for maps onto a finite module](../../local-rings/nakayama-surjectivity-criterion.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Expansion

- Prove that a finite module of finite projective dimension $d$ over a Noetherian local ring has a resolution of length $d$ by finite [free modules](../../../LinearAlgebra/bases-and-dimension/free-module.md) (The Stacks project authors, 2026, Tag 0CXF, Lemma 10.109.7).
- Prove that trivial summands can be removed from a finite free resolution, so that every map has image in $\mathfrak m$ times its target (The Stacks project authors, 2026, Tag 00OA, proof of Lemma 10.110.3, citing Lemma 10.102.2).
- Prove that a complex of free modules lifting the identity of $\kappa$ maps to any resolution of $\kappa$ (The Stacks project authors, 2026, Tag 00LS, Lemma 10.71.4).
- Prove that elements of $\mathfrak m$ whose images form a basis of $\mathfrak m/\mathfrak m^2$ generate $\mathfrak m$ (The Stacks project authors, 2026, Tag 00DV, Lemma 10.20.1 (8)).
- Prove that if $x_1, \ldots, x_n \in \mathfrak m$ map to a basis of $\mathfrak m/\mathfrak m^2$, $F_\bullet$ is a finite free resolution of $\kappa$ with every map having image in $\mathfrak m$ times its target, and $\alpha$ is a map from the Koszul complex on $x_1, \ldots, x_n$ to $F_\bullet$ inducing the identity on $\kappa$, then each $\alpha_i \otimes \kappa$ is injective, given that each map $\wedge^i \kappa^n \to \wedge^{i-1} \kappa^n \otimes_\kappa \mathfrak m/\mathfrak m^2$ is injective (The Stacks project authors, 2026, Tag 00OA, proof of Lemma 10.110.3).
- Prove that the map $\wedge^i \kappa^n \to \wedge^{i-1} \kappa^n \otimes_\kappa \mathfrak m/\mathfrak m^2$ induced by the Koszul differential is injective (stated without proof in The Stacks project authors, 2026, Tag 00OA, proof of Lemma 10.110.3).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.110 (Regular rings and global dimension), Lemma 10.110.3, <https://stacks.math.columbia.edu/tag/00OA>.
