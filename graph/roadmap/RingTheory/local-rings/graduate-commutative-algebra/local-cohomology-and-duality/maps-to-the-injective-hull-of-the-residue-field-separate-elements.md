# Maps to the injective hull of the residue field separate elements

Let $(R, \mathfrak m, \kappa)$ be a [local ring](../../local-rings-and-residue-fields/local-ring.md) and $E$ an [injective hull](injective-hull.md) of $\kappa$.

1. The submodule $\{x \in E : \mathfrak m x = 0\}$ of $E$ is the image of $\kappa$. So $\operatorname{Hom}_R(\kappa, E)$ is isomorphic to $\kappa$.
2. Let $M$ be an $R$-module and $x \in M$ with $x \ne 0$. Then there is a homomorphism $\varphi : M \to E$ with $\varphi(x) \ne 0$. In other words, the map

    $$
    M \longrightarrow \operatorname{Hom}_R(\operatorname{Hom}_R(M, E), E) , \qquad x \longmapsto (\varphi \mapsto \varphi(x)) ,
    $$

    is injective. In particular, $\operatorname{Hom}_R(M, E) \ne 0$ if $M \ne 0$.

## Depends on

- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../local-rings-and-residue-fields/residue-field-local-ring.md)
- [Injective hull of a module](injective-hull.md)

## Proof depends on

- [Essential extension of modules](essential-extension.md)

## Expansion

A good expansion proves the first item with the essential inclusion of $\kappa$, and the second one by the extension of a homomorphism from the submodule $Rx$.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.7 (Injective hull of the residue field), <https://stacks.math.columbia.edu/tag/08Z1> (not read; unverified), for the injective hull of the residue field.

The statements given here and their proofs are derived here.
