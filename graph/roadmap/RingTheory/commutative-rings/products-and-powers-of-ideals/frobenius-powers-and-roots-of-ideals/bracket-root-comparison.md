# Comparison between a bracket power and its Frobenius root

Suppose $R$ is a regular $F$-finite [commutative ring](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) of prime characteristic $p$, and $q=p^e$, $q'=p^{e'}$ with $e,e'\geq1$. Write $J^{[r]}$ for the [bracket power](bracket-power.md) and $J^{[1/r]}$ for the [Frobenius root](least-root.md) of an ideal $J$ at a power $r$ of $p$. For each [ideal](../../ideal.md) $J$ of $R$, if $q'\geq q$ then

$$ (J^{[q']})^{[1/q]} = J^{[q'/q]} \subseteq (J^{[1/q]})^{[q']}; $$

and if $q\geq q'$ then

$$ (J^{[q']})^{[1/q]} = J^{[1/(q/q')]} \subseteq (J^{[1/q]})^{[q']}. $$

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Frobenius power of an ideal](bracket-power.md)
- [The least ideal defining a Frobenius root](least-root.md)

## Proof depends on

- [The least ideal defining a Frobenius root](least-root.md)
- [Generators and iteration of Frobenius powers](generators-and-iteration.md)

## Expansion

- Prove $(J^{[q']})^{[1/q]} = J^{[q'/q]} \subseteq (J^{[1/q]})^{[q']}$ when $q'\geq q$ from the definitions of bracket powers and roots and iteration of bracket powers.
- Prove $J^{[p^{e'}]} \subseteq K^{[p^e]}$ if and only if $J \subseteq K^{[p^{e-e'}]}$ for any ideal $K$ in a regular ring, with $e\geq e'$.
- Prove $(J^{[q']})^{[1/q]} = J^{[1/(q/q')]} \subseteq (J^{[1/q]})^{[q']}$ when $q\geq q'$ from minimality in the definition of the root and iteration of bracket powers.
- Define a regular ring and an $F$-finite ring of prime characteristic.

## Sources

- M. Blickle, M. Mustață and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/pdf/math/0607660v2), Michigan Math. J. 57 (2008), 43–61; open copy arXiv:math/0607660v2 (1 May 2007), §2.1, Lemma 2.4(4), arXiv p. 4, proof arXiv pp. 4–5.
