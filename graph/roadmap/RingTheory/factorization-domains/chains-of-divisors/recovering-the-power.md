# Recovering an element from an exhaustive chain of divisor classes

Let $M$ be a commutative unique factorization monoid with zero. In its monoid of associate classes, take a nonzero class $q$ and a positive integer $n$. Suppose $c_0,\ldots,c_n$ increase strictly in divisibility order and, for every class $r$, one has $r\mid q$ exactly when $r$ occurs in this list. Then

$$q=(c_1)^n.$$

Here $c_1$ denotes the second entry. The equality takes place in the monoid of associate classes.

## Sources

- C. D. Godsil, [*An Introduction to the Moebius Function*](https://arxiv.org/pdf/1803.06664v1), arXiv:1803.06664v1 (2018), §3, p. 5, for the product-of-chains description of positive integer divisor lattices, in which a prime exponent is the length of its chain. The pinned reconstruction uses the specified exhaustive chain in a unique factorization monoid.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [DivisorChain.eq_pow_second_of_chain_of_has_chain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/ChainOfDivisors.lean#L181 "DivisorChain.eq_pow_second_of_chain_of_has_chain").
