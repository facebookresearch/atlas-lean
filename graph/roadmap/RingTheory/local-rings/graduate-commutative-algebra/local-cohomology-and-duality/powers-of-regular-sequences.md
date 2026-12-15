# Powers of regular sequences

Let $R$ be a [ring](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md), let $M$ be an [$R$-module](../../../../Algebra/modules/module.md), and let $r \geq 0$ be an integer.
Let $f_1,\ldots,f_r \in R$, and let $e_1,\ldots,e_r$ be positive integers.
Then $f_1,\ldots,f_r$ is an
[$M$-regular sequence](../../regular-sequence.md) if and only if
$f_1^{e_1},\ldots,f_r^{e_r}$ is an
[$M$-regular sequence](../../regular-sequence.md).

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Regular sequence on a module](../../regular-sequence.md)

## Proof depends on

None.

## Expansion

- Prove that for a short exact sequence of $R$-modules $0 \to M' \to M \to M'' \to 0$, a sequence regular on $M'$ and on $M''$ is regular on $M$ (Stacks Lemma 10.68.8).
- Prove that a power of a nonzerodivisor on $M$ is a nonzerodivisor on $M$ (Stacks Lemma 10.68.9, proof).
- Prove that a divisor of a nonzerodivisor on $M$ is a nonzerodivisor on $M$ (Stacks Lemma 10.68.9, proof).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.68 (Regular sequences), Lemma 10.68.9.
