# Normality makes the coefficient image stable under the full group

Let $B$ be a commutative semiring and $C$ a unital $B$-algebra, possibly noncommutative, with structure map $\iota:B\to C$. Let a group $G$ act on $C$ by semiring automorphisms. Suppose its normal subgroup $N$ acts faithfully on $C$, fixes the image of $B$ pointwise, and has no fixed elements in $C$ outside that image.

For every $g\in G$ and $b\in B$ one has $g\cdot\iota(b)\in\iota(B)$. Thus a translate of a coefficient still has a coefficient representative. This conclusion is about the image in $C$; it does not require $B\to C$ to be injective.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), Theorem 3.17(c) and the proof of (d), pp. 39–40, for stability of a fixed intermediate field under the finite Galois group.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsGaloisGroup.smul_mem_of_normal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsGaloisGroup/Basic.lean#L44 "IsGaloisGroup.smul_mem_of_normal").
