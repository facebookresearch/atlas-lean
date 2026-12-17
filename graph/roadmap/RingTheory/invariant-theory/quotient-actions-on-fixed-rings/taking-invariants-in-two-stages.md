# Recovering the image of the base by taking invariants in stages

Let $A,B$ be commutative rings with identity and $\iota:A\to B$ their algebra structure map. Let $G$ act on $B$ by ring automorphisms that commute with multiplication by scalars from $A$. Suppose that for each $b\in B$ fixed by all of $G$ there is some $a\in A$ with $b=\iota(a)$. Let $N$ be a normal subgroup of $G$.

View $B^N$ as an $A$-algebra, and let $G/N$ act on it by restricting representatives. If $b\in B^N$ is fixed by every coset, there exists $a\in A$ whose image in $B^N$ is $b$. This asserts existence of a preimage, not uniqueness: $\iota$ need not be injective.

## Sources

- A. Broer and J. Chuai, [*Modules of covariants in modular invariant theory*](https://arxiv.org/pdf/0709.0703v3), arXiv:0709.0703v3 (6 April 2009), proof of Lemma 2, p. 10, for the equality of the iterated invariant ring with the full invariant ring in the paper’s finite-group graded-algebra setting, with the normal subgroup the kernel of the action on the middle module. No semiring transport or arbitrary-group assertion is attributed to this calculation.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), proof of Theorem 3.17(d), p. 40, for the corresponding identity in a finite Galois extension.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [instIsInvariantSubtypeMemSubalgebraSubalgebraSubgroupQuotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Invariant/Basic.lean#L83 "instIsInvariantSubtypeMemSubalgebraSubalgebraSubgroupQuotient").
