# Frobenius powers commute with localization

Let $R$ be a commutative ring of prime characteristic $p$, let $q=p^e$ for an integer $e\geq 1$, and let $T\subseteq R$ be multiplicatively closed and contain $1$. Write $A=T^{-1}R$. For every ideal $J$ of $R$, its extension $JA$ satisfies

$$
(JA)^{[q]}=(J^{[q]})A.
$$

The bracket power on the left is formed in $A$, and the one on the right is formed in $R$. If $0\in T$, these are both the sole ideal of the zero ring.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Frobenius power of an ideal](bracket-power.md)
- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md)

## Proof depends on

- [Frobenius power of an ideal](bracket-power.md), for its generating powers.
- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md), for the fraction description of the extended ideal.

## Proof

Every element of $JA$ can be written $j/t$ with $j\in J$ and $t\in T$. Its $q$th power is $(j^q/1)(1/t^q)$, which lies in $(J^{[q]})A$. Conversely, the generators $j^q/1$ of $(J^{[q]})A$ are $q$th powers of elements $j/1$ of $JA$.

## Remarks

The citation refers to the arXiv preprint version.

## Sources

- M. Blickle, M. Mustață, and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/html/math/0607660v2), arXiv:math/0607660v2 (2007), §2.1, proof of Lemma 2.7(1) (p. 6), the bracket-power identity used in both inclusions.
