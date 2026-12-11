# Teichmüller lifts commute with a change of coefficient ring

Let $p$ be prime and let $u:R\to S$ be a unital homomorphism of commutative rings. Write $W_p(u):W_p(R)\to W_p(S)$ for its action on $p$-typical Witt vectors and $[a]$ for the lift with Witt coordinates $(a,0,0,\ldots)$. For every $a\in R$,

$$
 W_p(u)([a])=[u(a)].
$$

The map $u$ need not be injective or surjective.

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (26 September 2014), Theorem 2.6(i), p. 6, for the coordinate action on a map of rings, and Definition 4.6, p. 14, for the representative.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.map_teichmuller](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Teichmuller.lean#L119 "WittVector.map_teichmuller").
