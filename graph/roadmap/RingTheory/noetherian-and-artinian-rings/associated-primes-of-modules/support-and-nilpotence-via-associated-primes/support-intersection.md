# Nilpotent scalars are the intersection of the primes in the support

Let $R$ be a commutative ring with identity and let $M$ be a finitely generated $R$-module. A scalar $a\in R$ is nilpotent on $M$ when some integer $e\ge1$ satisfies $a^em=0$ for **every** $m\in M$. Thus these scalars form $\sqrt{\operatorname{Ann}_R(M)}$, where $\operatorname{Ann}_R(M)$ is the ideal of scalars that kill all of $M$.

This ideal of nilpotent scalars is given by

$$\sqrt{\operatorname{Ann}_R(M)}=\bigcap_{\mathfrak p\in\operatorname{Supp}_R(M)}\mathfrak p.$$

Here the support consists of primes at which $M$ localizes to a nonzero module. The intersection of an empty family of ideals is $R$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Support of a module](../../../modules/module-support.md)
- [Radical of an ideal](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)

## Proof depends on

- [The radical of an ideal is the intersection of the prime ideals containing it](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-intersection-primes.md)
- [The annihilator cuts out the support of a finite module](../../../local-rings/graduate-commutative-algebra/supports-and-annihilators/finite-module.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Definition (13.28) and Proposition (13.29) with its proof, p. 80; the result does not assume that $R$ is Noetherian.
