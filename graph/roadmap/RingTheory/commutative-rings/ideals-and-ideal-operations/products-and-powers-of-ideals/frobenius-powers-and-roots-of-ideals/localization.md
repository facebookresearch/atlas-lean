# Frobenius roots commute with localization

Let $R$ be a regular $F$-finite commutative ring of prime characteristic $p$. Fix an integer $e\geq 1$ and put $q=p^e$. Let $T\subseteq R$ be multiplicatively closed and contain $1$, and write $A=T^{-1}R$. For each ideal $L$ of $R$, write $LA=T^{-1}L$ for its extension to $A$. Then for every ideal $I$ of $R$,

$$
(IA)^{[1/q]}=(I^{[1/q]})A.
$$

The root on the left is taken in $A$, and the root on the right is taken in $R$ before extending the ideal. If $0\in T$, both sides are the unique ideal of the zero ring by the least-ideal definition of the root. Otherwise $A$ is regular because its local rings at primes are local rings of $R$, and it is $F$-finite by Example 2.1 of the cited paper.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [An $F$-finite ring](f-finite.md)
- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md)
- [The least ideal defining a Frobenius root](least-root.md)

## Proof depends on

- [The least ideal defining a Frobenius root](least-root.md)
- [Frobenius powers commute with localization](bracket-power-localization.md)
- [Frobenius powers preserve saturation at a multiplicative set](bracket-power-saturation.md)
- [Saturation of a submodule at a submonoid](../../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localized-at.md), for extension and contraction of ideals.

## Proof

The defining containment $I\subseteq (I^{[1/q]})^{[q]}$ extends to $IA\subseteq ((I^{[1/q]})A)^{[q]}$, since bracket powers commute with localization. Minimality gives $(IA)^{[1/q]}\subseteq (I^{[1/q]})A$.

For the reverse inclusion, let $K=(IA)^{[1/q]}$ and let $J=\{r\in R:r/1\in K\}$ be its contraction. Then $JA=K$ and $J$ is $T$-saturated, so $J^{[q]}$ is also $T$-saturated. The defining containment for $K$ now gives

$$
IA\subseteq K^{[q]}=(JA)^{[q]}=(J^{[q]})A.
$$

The contraction of $(J^{[q]})A$ is $J^{[q]}$ itself. Thus $I\subseteq J^{[q]}$, and minimality in $R$ gives $I^{[1/q]}\subseteq J$. Extending to $A$ yields $(I^{[1/q]})A\subseteq K$.

## Related results

- [Frobenius roots commute with completion of a local ring](completion.md)

## Remarks

The citation refers to the arXiv preprint version.

## Sources

- M. Blickle, M. Mustață, and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/html/math/0607660v2), arXiv:math/0607660v2 (2007), §2.1, Lemma 2.7(1) and its proof (p. 6); §2, Example 2.1 for preservation of $F$-finiteness.
