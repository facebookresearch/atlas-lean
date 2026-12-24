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
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md), for the cyclic module $R/\mathfrak p$ used in the proof.
- [Linear map](../../../../Algebra/modules/linear-map.md), for the embedding of that cyclic module into $M/N$.

## Expansion

The missing ingredients for the element-annihilator convention are the cyclic embedding criterion, the associated primes of a prime cyclic quotient, and the inclusions comparing the primes of a submodule, its ambient module and their quotient (Altman–Kleiman (17.2), (17.4)(2), (17.5)). The proof also uses the correspondence between submodules of $M/N$ and submodules of $M$ containing $N$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Definition (17.1), p. 101, and Proposition (17.9) and its proof, p. 102.
