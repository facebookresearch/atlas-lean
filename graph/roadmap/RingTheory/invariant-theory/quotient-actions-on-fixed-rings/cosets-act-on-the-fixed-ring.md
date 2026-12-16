# Cosets act by automorphisms on the fixed subring

Let a group $G$ act by unital ring automorphisms on a commutative ring $B$, and let $N\trianglelefteq G$. Write $B^N$ for the subring of elements fixed by every member of $N$. There is an action of $G/N$ by ring automorphisms on $B^N$ given by

$$(gN)\cdot b=g\cdot b\qquad(b\in B^N).$$

The output is again in $B^N$, and it does not depend on the representative $g$ of the coset. The action of $G$ on $B$ is not assumed faithful, and $G$ need not be finite.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), Theorem 3.17(c)–(d) and proof, pp. 39–40, for restriction to the fixed field of a normal subgroup in a finite Galois extension. The pinned construction applies to commutative rings, not just fields.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [instMulSemiringActionQuotientSubgroupSubtypeMemSubringSubring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Invariant/Basic.lean#L61 "instMulSemiringActionQuotientSubgroupSubtypeMemSubringSubring").
