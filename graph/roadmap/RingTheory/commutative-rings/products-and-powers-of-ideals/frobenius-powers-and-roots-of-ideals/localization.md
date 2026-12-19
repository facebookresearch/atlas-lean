# Frobenius roots commute with localization

Let $R$ be a regular $F$-finite commutative ring of prime characteristic $p$, and set $q=p^e$ for $e\geq1$. If $T$ is a multiplicatively closed subset of $R$ and $I$ an ideal, then

$$ (T^{-1}I)^{[1/q]}=T^{-1}(I^{[1/q]}) $$

as ideals of $T^{-1}R$. On the left the root is taken in the localized ring; on the right the root is taken in $R$ before extending the ideal.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [The least ideal defining a Frobenius root](least-root.md)

## Proof depends on

- [The least ideal defining a Frobenius root](least-root.md)
- [Frobenius power of an ideal](bracket-power.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [Saturation of a submodule at a submonoid](../../../ideals-and-constructions/localization-of-ideals-and-submodules/localized-at.md)
- [Tensoring with a flat module preserves exactness](../../../modules/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md), for flat base change of the kernel of multiplication by a denominator modulo an ideal.
- [The colon of an ideal by an element](../../../noetherian-and-artinian-rings/primary-decomposition/colon-by-an-element.md)

## Expansion

- Define a ring map $A \to B$ to be flat if for every injective $A$-[linear map](../../../../Algebra/modules/linear-map.md) $N'\to N$ the induced map $N'\otimes_A B\to N\otimes_A B$ is injective (used without definition in Blickle, Mustață and Smith, 2007, §2).
- Prove that the Frobenius endomorphism $F:R\to R$, $F(x)=x^p$, of a regular ring of prime characteristic $p$ is flat (used without proof in Blickle, Mustață and Smith, 2007, §2, citing E. Kunz, *Characterizations of regular local rings of characteristic p*, 1969).
- Prove that for a multiplicatively closed subset $T$ of $R$, every ideal of $T^{-1}R$ is $T^{-1}J$ for an ideal $J$ of $R$ with $(J : s) = J$ for all $s \in T$ (used without proof in Blickle, Mustață and Smith, 2007, §2.1, proof of Lemma 2.7(1)).
- Prove that if $I$ is an ideal of $R$ with $(I : s) = I$ for all $s \in T$ and $\mathfrak a$ is an ideal of $R$ with $T^{-1}\mathfrak a \subseteq T^{-1}I$, then $\mathfrak a \subseteq I$ (used without proof in Blickle, Mustață and Smith, 2007, §2.1, proof of Lemma 2.7(1)).
- Prove that the [Frobenius power](bracket-power.md) satisfies $T^{-1}(\mathfrak a^{[q]})=(T^{-1}\mathfrak a)^{[q]}$ for every ideal $\mathfrak a$ of $R$ and every multiplicatively closed subset $T$ of $R$ (used without proof in Blickle, Mustață and Smith, 2007, §2.1, proof of Lemma 2.7(1)).

## Related results

- [The Frobenius power endomorphism](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md)

## Sources

- M. Blickle, M. Mustață and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/pdf/math/0607660v2), arXiv:math/0607660v2 (1 May 2007), §2.1, Lemma 2.7(1) and its proof, p. 6.
