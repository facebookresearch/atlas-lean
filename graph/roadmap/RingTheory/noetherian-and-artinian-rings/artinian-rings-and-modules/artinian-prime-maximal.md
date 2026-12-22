# Every prime ideal of an Artinian ring is maximal

Let $R$ be a commutative ring with identity that is Artinian: every descending chain of ideals of $R$ is eventually constant. In Mathlib's formulation $R$ is Artinian as a module over itself, meaning that strict inclusion of ideals of $R$ is a well-founded relation, which is the same condition (see [Artinian ring](artinian-ring.md)). Then every prime ideal $\mathfrak p$ of $R$ is a maximal ideal: $\mathfrak p \ne R$, and the only ideals of $R$ containing $\mathfrak p$ are $\mathfrak p$ and $R$. The zero ring has no prime ideal, so the statement is vacuous for it.

## Remarks

- In Altman and Kleiman’s solution to Exercise (16.30), the deduction for a prime ideal uses the first part on the quotient by that ideal: [An Artinian integral domain is a field](artinian-domain-field.md).

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, Worldwide Center of Mathematics, open copy under the CC BY-NC-SA 3.0 license at <https://web.mit.edu/18.705/www/13Ed.pdf>. The prime-maximal assertion is posed as an exercise in the second part of (16.30), p. 100, as a deduction from the domain case; the exercise is repeated on p. 219 and solved on p. 220. The rings here are commutative with identity; see (1.1), p. 1.
- The Stacks Project, version 58aa526, Lemma 10.53.6, the clause on prime ideals, <https://stacks.math.columbia.edu/tag/00JB>.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [prime ideals of a commutative Artinian ring are maximal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L539 "IsArtinianRing.isMaximal_of_isPrime").
