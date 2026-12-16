# A Frobenius membership test for the prime exponent

Let $R$ be a [commutative ring](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) of prime characteristic $p$ (that is, $p$ is a [prime number](../../../../NumberTheory/primes-primality/prime-number.md) and $p\cdot1=0$ in $R$). Assume that its Frobenius endomorphism $F:R\to R$, given by $F(u)=u^p$, is [faithfully flat](../../../modules/flat-modules-and-exact-tensor-products/faithfully-flat-module.md). For every [ideal](../../ideal.md) $J$ of $R$ and every $u\in R$,

$$
u^p\in J^{[p]}\quad\Longleftrightarrow\quad u\in J.
$$

Here $J^{[p]}$ is the [Frobenius power](bracket-power.md) of $J$. The quantifiers include $J=(0)$, $J=R$, and $u=0$.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Frobenius power of an ideal](bracket-power.md)
- [Faithfully flat module](../../../modules/flat-modules-and-exact-tensor-products/faithfully-flat-module.md)
- [Extension and contraction of ideals along a ring homomorphism](../../prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)

## Proof depends on

None.

## Expansion

- Prove that an ideal of $R$ is the [contraction of its extension](../../prime-ideals-and-radicals/extension-and-contraction-of-ideals.md) along a faithfully flat ring map $R\to S$ (used without proof in Blickle, Mustață and Smith, 2007, arXiv:math/0607660v2, §2, notation, p. 3).
- Prove that extension of scalars along the Frobenius map carries $R/J$ to $R/J^{[p]}$, that is, $R\otimes_{R,F}R/J\cong R/J^{[p]}$ as $R$-modules (stated without proof in Blickle, Mustață and Smith, 2007, arXiv:math/0607660v2, §2, notation, p. 3).

## Sources

- M. Blickle, M. Mustață and K. E. Smith, *Discreteness and rationality of F-thresholds*, [arXiv:math/0607660v2](https://arxiv.org/pdf/math/0607660v2) (2007), read, §2, notation, p. 3; published as Michigan Math. J. 57 (2008), 43–61.
