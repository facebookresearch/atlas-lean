# Frobenius roots commute with localization

Let $R$ be a regular $F$-finite commutative ring of prime characteristic $p$, and set $q=p^e$ for $e\geq1$. If $T$ is a multiplicatively closed subset of $R$ and $I$ an ideal, then

$$ (T^{-1}I)^{[1/q]}=T^{-1}(I^{[1/q]}) $$

as ideals of $T^{-1}R$. On the left the root is taken in the localized ring; on the right the root is taken in $R$ before extending the ideal.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md)
- [The least ideal defining a Frobenius root](least-root.md)

## Proof depends on

- [The least ideal defining a Frobenius root](least-root.md)
- [Frobenius power of an ideal](bracket-power.md)
- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md)
- [Saturation of a submodule at a submonoid](../../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localized-at.md)
- [Tensoring with a flat module preserves exactness](../../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md), for flat base change of the kernel of multiplication by a denominator modulo an ideal.

## Expansion

One needs extension and contraction for saturated ideals under localization, compatibility of bracket powers with localization, and the flat-Frobenius calculation with colon ideals in the reverse inclusion.

## Related results

- [The Frobenius power endomorphism](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md)

## Sources

- M. Blickle, M. Mustață and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/pdf/math/0607660v2), arXiv:math/0607660v2 (1 May 2007), §2.1, Lemma 2.7(1) and its proof, p. 6.
