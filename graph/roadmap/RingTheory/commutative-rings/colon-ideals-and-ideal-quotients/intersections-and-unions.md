# Colons turn intersections of targets and unions of test sets into intersections

Let $R$ be a unital semiring, not necessarily commutative, and $M$ a left $R$-semimodule, with a commutative monoid as its additive structure. Let $(N_i)_{i\in A}$ be any family of subsemimodules of $M$ and $(S_j)_{j\in B}$ any family of subsets of $M$. Then

$$
\left(\bigcap_{i\in A}N_i:\bigcup_{j\in B}S_j\right)
=\bigcap_{i\in A}\bigcap_{j\in B}(N_i:S_j).
$$

The intersection on the left is taken in $M$; the intersection on the right is taken among left ideals of $R$. No nonemptiness or finiteness is assumed for either family. Here $(N:S)$ denotes the left ideal of scalars that send every member of $S$ into $N$.

## Sources

- Ben Lynn, [*Commutative Algebra: Ideal Quotients*](https://crypto.stanford.edu/pbc/notes/commalg/idealquotient.html), revision of 30 January 2026 (server Last-Modified), last two identities, for commutative ideals with an intersection in the first argument or an ideal sum in the second. The simultaneous formula with arbitrary test sets is the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Submodule.iInf_colon_iUnion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Colon.lean#L71 "Submodule.iInf_colon_iUnion").
