# Dimension formula for a Cohen–Macaulay local ring

Let $R$ be a [Cohen–Macaulay local ring](cohen-macaulay-local-ring.md). For every prime ideal
$\mathfrak p$ of $R$,

$$
\dim R = \dim R_{\mathfrak p} + \dim R/\mathfrak p,
$$

that is, $\dim R = \operatorname{ht} \mathfrak p + \dim R/\mathfrak p$. Moreover, every maximal
chain of primes of $R$ has length $\dim R$.

## Expansion

A good expansion of this node links, under Depends on, each notion its statement is built from that has no page of its own: prime ideals; localization of a ring at a prime ideal. It also links, under Proof depends on, the results its proof uses that have no page of their own: that elements cutting the dimension of the support of a Cohen–Macaulay module form a regular sequence (Stacks Proposition 10.103.4); that the associated primes $\mathfrak p$ of a Cohen–Macaulay module satisfy $\dim R/\mathfrak p = \dim \operatorname{Supp}(M)$ (Stacks Lemma 10.103.7).

## Depends on

- [Cohen–Macaulay local ring](cohen-macaulay-local-ring.md)
- [Krull dimension of a commutative semiring](../krull-dimension/krull-dimension.md)

## Proof depends on

- [The height of a prime ideal of a commutative ring equals the Krull dimension of the localization at it](../height-equals-dimension-localization.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.104 (Cohen-Macaulay rings), Lemmas 10.104.3 and 10.104.4,
  <https://stacks.math.columbia.edu/tag/00N7>.
