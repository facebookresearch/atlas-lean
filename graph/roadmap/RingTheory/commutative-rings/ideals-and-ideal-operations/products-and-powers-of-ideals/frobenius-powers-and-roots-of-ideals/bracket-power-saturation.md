# Frobenius powers preserve saturation at a multiplicative set

Let $R$ be a regular $F$-finite commutative ring of prime characteristic $p$, let $q=p^e$ for an integer $e\geq 1$, and let $T\subseteq R$ be multiplicatively closed and contain $1$. An ideal $J$ of $R$ is $T$-saturated when, for every $t\in T$ and $x\in R$, the condition $tx\in J$ implies $x\in J$. If $J$ is $T$-saturated, then $J^{[q]}$ is $T$-saturated. In particular, when $0\in T$ the hypothesis forces $J=R$, and $J^{[q]}=R$.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [An $F$-finite ring](f-finite.md)
- [Frobenius power of an ideal](bracket-power.md)
- [Saturation of a submodule at a submonoid](../../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localized-at.md)

## Proof depends on

- [Frobenius powers of colons by an element](bracket-power-element-colon.md)

## Proof

Fix $t\in T$. Write $(L:u)=\{x\in R:ux\in L\}$ for the colon of an ideal $L$ by an element $u\in R$. Saturation gives $(J:t)=J$. The colon identity therefore gives

$$
(J^{[q]}:t^q)=(J:t)^{[q]}=J^{[q]}.
$$

If $x\in R$ satisfies $tx\in J^{[q]}$, then $t^qx=t^{q-1}(tx)\in J^{[q]}$, so $x\in (J^{[q]}:t^q)=J^{[q]}$. This proves saturation for every $t\in T$.

## Remarks

The citation refers to the arXiv preprint version.

## Sources

- M. Blickle, M. Mustață, and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/html/math/0607660v2), arXiv:math/0607660v2 (2007), §2.1, proof of Lemma 2.7(1) (p. 6), the saturation argument in the reverse inclusion.
