# Frobenius roots commute with localization

Let $R$ be a regular $F$-finite commutative ring of prime characteristic $p$, and set $q=p^e$ for $e\geq1$. If $T$ is a multiplicatively closed subset of $R$ and $I$ an ideal, then

$$ (T^{-1}I)^{[1/q]}=T^{-1}(I^{[1/q]}) $$

as ideals of $T^{-1}R$. On the left the root is taken in the localized ring; on the right the root is taken in $R$ before extending the ideal.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [Frobenius power of an ideal](bracket-power.md)
- [The least ideal defining a Frobenius root](least-root.md)

## Proof depends on

- [The least ideal defining a Frobenius root](least-root.md)
- [Frobenius power of an ideal](bracket-power.md), for compatibility of bracket powers with localization in Lemma 2.7(1).
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [Saturation of a submodule at a submonoid](../../../ideals-and-constructions/localization-of-ideals-and-submodules/localized-at.md), for extension and contraction of saturated ideals.
- [The colon of an ideal by an element](../../../noetherian-and-artinian-rings/primary-decomposition/colon-by-an-element.md)
- [Tensoring with a flat module preserves exactness](../../../modules/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md), for flat base change of the kernel of multiplication by a denominator modulo an ideal.
- Flatness of the Frobenius morphism on regular rings, cited to Kunz in the source's §2, and exactness of extension of scalars via its iterates.

## Expansion

Follow §2.1, Lemma 2.7(1) and its proof.

1. Start from $I\subseteq (I^{[1/q]})^{[q]}$. [Localize](../../../../Algebra/modules/module-localization.md) and use compatibility of [bracket powers](bracket-power.md) with localization to obtain

   $$
   T^{-1}I\subseteq T^{-1}((I^{[1/q]})^{[q]})=(T^{-1}(I^{[1/q]}))^{[q]}.
   $$

   Apply [minimality of the Frobenius root](least-root.md) in $T^{-1}R$ to obtain $(T^{-1}I)^{[1/q]}\subseteq T^{-1}(I^{[1/q]})$.

2. Use extension and contraction for [saturated ideals](../../../ideals-and-constructions/localization-of-ideals-and-submodules/localized-at.md) to write $(T^{-1}I)^{[1/q]}=T^{-1}J$, with $J$ an ideal of $R$ satisfying the [colon](../../../noetherian-and-artinian-rings/primary-decomposition/colon-by-an-element.md) condition $(J:s)=J$ for every $s\in T$.

3. Supply the flatness of the Frobenius morphism $F:R\to R$, $F(x)=x^p$, on regular rings, cited to Kunz in the source's §2. Apply [exactness of tensoring with a flat module](../../../modules/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md) to the kernel of multiplication by $s$ on $R/J$ under extension of scalars via $F^e$ to obtain $(J^{[q]}:s^q)=J^{[q]}$. Deduce $(J^{[q]}:s)=J^{[q]}$ for every $s\in T$.

4. Use the defining containment for the localized root and compatibility of bracket powers with localization to obtain

   $$
   T^{-1}I\subseteq (T^{-1}J)^{[q]}=T^{-1}(J^{[q]}).
   $$

   Contract this containment to $R$ using saturation of $J^{[q]}$ from the preceding step to obtain $I\subseteq J^{[q]}$.

5. Apply [minimality of the Frobenius root](least-root.md) in $R$ to obtain $I^{[1/q]}\subseteq J$. Extend this containment to obtain $T^{-1}(I^{[1/q]})\subseteq T^{-1}J=(T^{-1}I)^{[1/q]}$, the reverse inclusion.

## Related results

- [The Frobenius power endomorphism](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md)

## Sources

- M. Blickle, M. Mustață and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/pdf/math/0607660v2), arXiv:math/0607660v2 (1 May 2007), §2.1, Lemma 2.7(1) and its proof, p. 6.
