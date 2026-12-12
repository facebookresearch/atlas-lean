# The Jacobson radical of an ideal in an Artinian ring

Let $I$ be any ideal of a commutative Artinian ring $R$ with identity. Its Jacobson radical, the intersection of the maximal ideals containing $I$, is its ordinary radical:

$$\bigcap_{\substack{\mathfrak m\text{ maximal}\\ I\subseteq\mathfrak m}}\mathfrak m
=\sqrt I=\{x\in R:x^k\in I\text{ for some }k\ge1\}.$$

For $I=(0)$ this identifies the Jacobson radical of the ring with the ideal of its nilpotent elements. No properness of $I$ is required: for $I=R$ the family on the left is empty and its intersection is $R$.

## Related results

- [Every prime ideal of an Artinian ring is maximal](../artinian-prime-maximal.md)

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Corollary 16.2, pp. 75–76: the nilradical equals the Jacobson radical of a commutative Artinian ring. This is the case $I=(0)$ only.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsArtinianRing.jacobson_eq_radical](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Ring.lean#L65 "IsArtinianRing.jacobson_eq_radical").
