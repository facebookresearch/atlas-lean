# An essentially finite-type formally unramified algebra over a field is reduced

Let $K$ be a field and $A$ a commutative unital $K$-algebra that is a localization of a finitely generated $K$-algebra, up to $K$-algebra isomorphism. If $A$ is formally unramified over $K$, then $A$ is reduced: for $a\in A$, the equality $a^n=0$ for some positive integer $n$ implies $a=0$. No perfection assumption on $K$ is required.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), Proposition 8.6(a)–(b) and proof, pp. 106–107, for reducedness of finite-dimensional étale algebras, including after extension of the base field. The pinned conclusion concerns the algebra itself under the essentially finite-type and formally unramified hypotheses.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.143.4, proof of the forward implication, Tag 00U3](https://stacks.math.columbia.edu/tag/00U3), for the decomposition into fields in the ordinary étale case.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.FormallyUnramified.isReduced_of_field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Unramified/Field.lean#L121 "Algebra.FormallyUnramified.isReduced_of_field").
