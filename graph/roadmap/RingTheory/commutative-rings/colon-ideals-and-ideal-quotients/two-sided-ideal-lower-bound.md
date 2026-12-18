# A two-sided ideal is contained in each of its colons

Let $R$ be a unital semiring, $I$ a two-sided ideal and $S$ any subset of $R$. Then $I\subseteq(I:S)$, where the right side consists of all $r\in R$ satisfying $rs\in I$ for every $s\in S$. No commutativity of $R$ or closure of $S$ is required.

## Sources

- Ben Lynn, [*Commutative Algebra: Ideal Quotients*](https://crypto.stanford.edu/pbc/notes/commalg/idealquotient.html), revision of 30 January 2026 (server Last-Modified), first identity following the integer example, for two ideals of a commutative ring. The two-sided hypothesis and arbitrary test set give the pinned semiring form.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.le_colon](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Colon.lean#L68 "Ideal.le_colon").
