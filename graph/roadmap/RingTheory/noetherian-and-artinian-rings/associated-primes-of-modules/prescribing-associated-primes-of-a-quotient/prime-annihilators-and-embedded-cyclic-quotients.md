# Prime annihilators of elements and embedded cyclic quotients

Let $R$ be a commutative ring with identity, $M$ an $R$-module and $\mathfrak p$ a prime ideal of $R$. For $x\in M$ let $\operatorname{Ann}_R(x)=\{r\in R:rx=0\}$, and let $\operatorname{Ass}_R(M)$ be the set of the prime ideals that are equal to $\operatorname{Ann}_R(x)$ for some nonzero $x\in M$.

1. $\mathfrak p\in\operatorname{Ass}_R(M)$ if and only if there is an injective $R$-linear map $R/\mathfrak p\to M$. If $\mathfrak p=\operatorname{Ann}_R(x)$, such a map sends the class of $r$ to $rx$, and its image is $Rx$.
2. Every nonzero element of $R/\mathfrak p$ has the annihilator $\mathfrak p$. So $\operatorname{Ass}_R(R/\mathfrak p)=\{\mathfrak p\}$.

No Noetherian hypothesis is needed for associated primes in this sense, where the annihilator itself is prime.

## Depends on

- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Module over a semiring](../../../../Algebra/modules/module.md), here over the ring $R$
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)

## Proof depends on

- [First isomorphism theorem for modules](../../../../Algebra/modules/first-isomorphism-theorem-modules.md), for the map $R\to M$, $r\mapsto rx$, with kernel $\operatorname{Ann}_R(x)$ and image $Rx$

## Related results

- [Testing an associated prime by embedding a cyclic quotient](../cyclic-submodule-test.md), over a Noetherian ring and with the radicals of annihilators

## Expansion

Compare the two items with the numbered places of the book cited below.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Definition (17.1) and Lemma (17.2), p. 101, for item 1, and (17.4)(2) for item 2.
- The proofs are derived here.
