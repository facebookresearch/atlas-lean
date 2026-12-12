# Étaleness is preserved by extension of scalars

Suppose $R$, $A$ and $B$ are commutative rings with identity, with $R$-algebra structures on $A$ and $B$. If $A$ is étale over $R$, then $B\otimes_R A$, with $B$ acting on its first factor, is étale over $B$. The map $R\to B$ need not be injective or flat.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.143.3(3), Tag 00U2](https://stacks.math.columbia.edu/tag/00U2), for arbitrary base change of étale maps.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), Proposition 8.11, p. 108, for extension of the base field of an étale algebra; the ring-theoretic statement does not require fields.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.Etale.baseChange](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/Basic.lean#L238 "Algebra.Etale.baseChange").
