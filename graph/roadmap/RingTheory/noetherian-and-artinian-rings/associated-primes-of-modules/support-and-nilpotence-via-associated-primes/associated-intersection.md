# The intersection of the associated primes detects nilpotent scalars

Suppose $R$ is a commutative Noetherian ring with identity and $M$ is a finitely generated $R$-module. A prime ideal belongs to $\operatorname{Ass}_R(M)$ when it is the annihilator of a nonzero element of $M$. Then

$$\sqrt{\operatorname{Ann}_R(M)}=\bigcap_{\mathfrak q\in\operatorname{Ass}_R(M)}\mathfrak q.$$

Thus $a\in R$ belongs to every associated prime exactly when **one** positive power of $a$ annihilates the entire module. If the indexing set is empty, the intersection is the whole ring.

## Depends on

- [Noetherian ring](../../noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Radical of an ideal](../../../commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md)
- [Over a Noetherian ring, the annihilator of a nonzero element lies in an associated prime](../associated-primes-nonempty.md), for the element-annihilator convention over a Noetherian ring.

## Proof depends on

- [Nilpotent scalars are the intersection of the primes in the support](support-intersection.md)
- [Support is the union of the closed sets of the associated primes](support-union.md)

## Expansion

The proof needs the support-intersection formula together with the description of support by prime containment, at the hypotheses of (13.29) and (17.17).

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Theorem (17.19) and its proof, p. 103; Definitions (13.28), p. 80, and (17.1), p. 101, for the conventions.
