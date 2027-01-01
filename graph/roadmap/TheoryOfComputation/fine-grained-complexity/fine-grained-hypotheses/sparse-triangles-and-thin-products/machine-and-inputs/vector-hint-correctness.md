# Vector-hinted Boolean product specification

Fix real numbers $\tau,a_2,a_3$. For each positive integer $n$, put
$t=\lfloor n^\tau\rfloor$. The three input blocks, in order, are:

1. The dimensions $n,t$ and a Boolean matrix $M$ of size $n\times t$.
2. A Boolean matrix $V$ of size $t\times n$.
3. A column index $i$ of $V$.

Each matrix is stored by rows with one word, $0$ or $1$, per entry. The
answer is the column of $MV$ selected by $i$. Its $n$ words follow the last
input in row order. For each row $r$ of $M$, the required bit is

$$
y_r=\bigvee_{h=1}^{t}(M_{rh}\wedge V_{hi}),
$$

where the positions in the inner dimension are numbered from $1$ and an
empty disjunction is $0$.

The vector-hinted problem admits exponents $(a_2,a_3)$ at $\tau$ if a single
triple of restricted word RAM programs meets the phase bounds with this
output for every choice of $n,M,V,i$ and every allowed word width.

## Depends on

- [Phase access and timing on the restricted word RAM](phased-word-ram.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Natural-valued floor and ceiling](../../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)
- [OR/AND Boolean semiring](../../../../../ComputerScience/heuristic-search-and-planning/constraint-satisfaction-consistency-and-width/bool-semiring.md)

## Proof depends on

None.

## Expansion

Locate the width, the three input blocks and the output convention for the
selected column in the definition of the vector hint.

## Sources

- Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), arXiv:2610.06783v1 (2026), §5.4, unrefereed preprint.
- Lean formalization, anthropics/formal-math at `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, [`AchievesVHinted`, `3sum-apsp/PaperStatements.lean`, lines 3621–3694](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3621-L3694).
