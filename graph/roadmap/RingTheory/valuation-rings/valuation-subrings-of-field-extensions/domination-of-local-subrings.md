# The domination order on local subrings

Let $T$ be a commutative ring with identity, and let $A$ and $B$ be local unital subrings of $T$. In the domination order, $A\le B$ means that $A\subseteq B$ and the inclusion is a local homomorphism: an element of $A$ that becomes a unit of $B$ was already a unit of $A$. In terms of maximal ideals, the same condition is

$$A\subseteq B\qquad\text{and}\qquad \mathfrak m_B\cap A=\mathfrak m_A.$$

It is $B$, the larger ring in this relation, that **dominates** $A$.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, (26.7), p. 158, for domination via the maximal ideals and the local inclusion.
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [Definition 10.50.1(1), Tag 00I9](https://stacks.math.columbia.edu/tag/00I9), for two local subrings of a field; the ambient commutative ring need not be a field in the pinned statement.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [LocalSubring.le_def](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/LocalSubring.lean#L76 "LocalSubring.le_def").
