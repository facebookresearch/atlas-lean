# Associated primes of the union of a chain of submodules

Let $M$ be a module over a commutative ring $R$ with identity. Write $\operatorname{Ass}_R(X)$ for the prime ideals $\mathfrak p$ for which some nonzero $x\in X$ has $\mathfrak p=\{r\in R:rx=0\}$. This is equality with an element's annihilator, not merely with its radical.

Let $\mathcal C$ be a nonempty family of submodules of $M$, any two comparable by inclusion. The associated primes of its union are given by

$$\operatorname{Ass}_R\!\left(\bigcup_{L\in\mathcal C}L\right)=\bigcup_{L\in\mathcal C}\operatorname{Ass}_R(L).$$

## Depends on

- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Module over a semiring](../../../../Algebra/modules/module.md), for the scalar action used in an element's annihilator.
- [Submodule](../../../../Algebra/modules/submodule.md), for submodules ordered by inclusion.
- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md), for comparability in that order.
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- [Submodule](../../../../Algebra/modules/submodule.md), for the inherited scalar action: an element of a member of the chain is acted on by the same scalars in the union.

## Expansion

The needed prerequisites are associated primes defined by element annihilators over an arbitrary commutative ring, the submodule structure on a nonempty chain union, and invariance of an element's annihilator under submodule inclusion.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Definition (17.1), p. 101, for the convention on associated primes; first paragraph of the proof of Proposition (17.9), p. 102, for this chain-union identity.
