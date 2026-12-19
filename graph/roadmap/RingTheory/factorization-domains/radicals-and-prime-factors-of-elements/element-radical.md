# The radical of an element with unique factorization

Let $M$ be a commutative monoid with zero, cancellation by nonzero elements, unique factorization and a fixed normalization of associates. Write $P(a)$ for the finite set of normalized prime factors of $a$, counting each representative once. Its **radical** is the element

$$\operatorname{rad}(a)=\prod_{p\in P(a)}p.$$

An empty product is $1$; in particular this convention defines the radical at $a=0$, where the factor set is empty.

## Sources

- Jineon Baek and Seewoo Lee, [*Formalizing Mason–Stothers Theorem and its Corollaries in Lean 4*](https://arxiv.org/pdf/2408.15180v1), arXiv:2408.15180v1 (2024), Definition 1, p. 2, for nonzero polynomials over a field, and §4.2, pp. 5–6, for the monoid construction including zero.
- Greg Martin and Winnie Miao, [*abc Triples*](https://arxiv.org/pdf/1409.2974v1), arXiv:1409.2974v1 (2014), §1, p. 1, for the integer radical.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [UniqueFactorizationMonoid.radical](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Radical/Basic.lean#L143 "UniqueFactorizationMonoid.radical").
