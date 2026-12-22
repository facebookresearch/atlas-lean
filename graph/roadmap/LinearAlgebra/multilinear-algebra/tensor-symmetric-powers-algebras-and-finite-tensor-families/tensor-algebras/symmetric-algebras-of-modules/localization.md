# Symmetric algebras commute with localization

Let $S$ be a multiplicatively closed subset of a commutative ring $R$ with identity, and let $M$ be an $R$-module. Localizing $\operatorname{Sym}_R(M)$ at the images of the elements of $S$ gives the symmetric algebra of the localized module over the localized ring. In symbols, there is a canonical $S^{-1}R$-algebra isomorphism

$$
S^{-1}\!\left(\operatorname{Sym}_R(M)\right)\;\cong\;\operatorname{Sym}_{S^{-1}R}(S^{-1}M).
$$

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../../Algebra/modules/module.md)
- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md)
- [The symmetric algebra of a semimodule](symmetric-algebra.md)

## Proof depends on

- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md)
- [The symmetric algebra of a semimodule](symmetric-algebra.md)
- [Tensoring two module localization maps](localizing-tensor-factors.md)

## Expansion

The tensor comparison in Stacks 00DL uses the localized ring as scalars on the localized factors; [IsLocalization.moduleTensorEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/BaseChange.lean#L132 "IsLocalization.moduleTensorEquiv") compares that tensor product with the one over the original ring. The symmetric-algebra assertion in 0C6F also uses compatibility of localization with the direct sum of tensor powers and the quotient by the commutation relations (00DM).

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 0C6F](https://stacks.math.columbia.edu/tag/0C6F), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Lemma 10.13.6, symmetric-algebra assertion and the hint pointing to Tag 00DL.
- The Stacks Project, *Commutative Algebra*, [Tag 00DL](https://stacks.math.columbia.edu/tag/00DL), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, the tensor-localization isomorphism used in the hint.
