# The divisors of a positive power of a prime form an exhaustive chain

Let $M$ be a commutative monoid with zero in which nonzero factors cancel. Write $A$ for its monoid of associate classes, ordered by divisibility. Let $p\in A$ be prime and let $n$ be a positive integer. There are classes $c_0,\ldots,c_n$ in strictly increasing divisibility order, with $c_1=p$, such that for every $r\in A$,

$$r\mid p^n\quad\Longleftrightarrow\quad r=c_i\text{ for some }0\le i\le n.$$

Thus the enumeration has $n+1$ entries and accounts for every divisor class, not just a selection of comparable ones.

## Sources

- C. D. Godsil, [*An Introduction to the Moebius Function*](https://arxiv.org/pdf/1803.06664v1), arXiv:1803.06664v1 (2018), §2, p. 4, for the length convention, and §3, p. 5, for the divisor chain of a positive integer prime power. The pinned assertion is about associate classes in a monoid.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [DivisorChain.exists_chain_of_prime_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/ChainOfDivisors.lean#L66 "DivisorChain.exists_chain_of_prime_pow").
