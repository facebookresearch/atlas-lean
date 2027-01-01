# A quotient with a prescribed subset of associated primes

Let $R$ be a commutative ring with identity and $M$ an $R$-module. For an $R$-module $X$, the notation $\operatorname{Ass}_R(X)$ here means the set of prime ideals equal to $\operatorname{Ann}_R(x)=\{r\in R:rx=0\}$ for some nonzero $x\in X$. It is the annihilator itself, not its radical, that must equal the prime.

Choose any subset $S\subseteq\operatorname{Ass}_R(M)$. There is a submodule $N\subseteq M$ for which both equalities hold:

$$\operatorname{Ass}_R(M/N)=S,\qquad \operatorname{Ass}_R(N)=\operatorname{Ass}_R(M)\setminus S.$$

## Depends on

- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Module over a semiring](../../../../Algebra/modules/module.md), for the action defining $\operatorname{Ann}_R(x)$.
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Quotient module](../../../../Algebra/modules/quotient-module.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- [Associated primes of the union of a chain of submodules](chain-union.md)
- [Zorn's lemma](../../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md), applied to submodules whose associated primes avoid $S$.
- [Prime annihilators of elements and embedded cyclic quotients](prime-annihilators-and-embedded-cyclic-quotients.md), for a submodule $N'/N\cong R/\mathfrak p$ of $M/N$ and its associated primes
- [Associated primes of a submodule and of its quotient, by annihilators of elements](associated-primes-of-a-submodule-and-its-quotient.md), for $N\subseteq N'$ and for $N\subseteq M$
- [First isomorphism theorem for modules](../../../../Algebra/modules/first-isomorphism-theorem-modules.md), for the restriction of the quotient map to the preimage $N'$ of a submodule of $M/N$: its kernel is $N$, so $N'/N$ is isomorphic to that submodule

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Definition (17.1), p. 101, and Proposition (17.9) and its proof, p. 102.
