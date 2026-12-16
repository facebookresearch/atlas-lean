# Dimension formula for a Cohen–Macaulay local ring

Let $R$ be a [Cohen–Macaulay local ring](cohen-macaulay-local-ring.md). For every prime ideal
$\mathfrak p$ of $R$,

$$
\dim R = \dim R_{\mathfrak p} + \dim R/\mathfrak p,
$$

that is, $\dim R = \operatorname{ht} \mathfrak p + \dim R/\mathfrak p$. Moreover, every maximal
chain of primes of $R$ has length $\dim R$.

## Expansion

- Prove that every maximal chain of primes of a Noetherian local ring with a maximal Cohen–Macaulay module has length $\dim R$ (The Stacks Project, Tag 0AAE).

## Depends on

- [Cohen–Macaulay local ring](cohen-macaulay-local-ring.md)
- [Krull dimension of a commutative semiring](../krull-dimension/krull-dimension.md)
- [Prime ideal of a commutative ring](../../commutative-rings/prime-ideals-and-radicals/prime-ideal.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)

## Proof depends on

- [The height of a prime ideal of a commutative ring equals the Krull dimension of the localization at it](../height-equals-dimension-localization.md)
- [Elements cutting the dimension of the support of a Cohen–Macaulay module form a regular sequence](cohen-macaulay-dimension-cutting-regular-sequence.md)
- [Associated primes of a finite Cohen–Macaulay module are minimal in its support](cohen-macaulay-associated-primes.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.104 (Cohen-Macaulay rings), Lemmas 10.104.3 and 10.104.4,
  <https://stacks.math.columbia.edu/tag/00N7>.
