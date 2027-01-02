# Matrix-vector-hinted Boolean product specification

Fix real numbers $\tau,a_2,a_3$. For each positive integer $n$, put
$t=\lfloor n^\tau\rfloor$. The three input blocks, in order, are:

1. The dimensions $n,t$ and Boolean matrices $N$ of size $n\times n$ and
   $V$ of size $t\times n$, stored by rows with one word, $0$ or $1$, per entry.
2. An ordered list $I=(I_1,\ldots,I_t)$ of column indices of $N$. Indices
   may repeat.
3. A column index $j$ of $V$.

The answer occupies the next $n$ words after $j$, in row order. For each row
$r$ of $N$, the required bit is

$$
y_r=\bigvee_{h=1}^{t}(N_{r,I_h}\wedge V_{hj}).
$$

Position $h$ in the list selects the column paired with row $h$ of $V$,
even if another position selects the same column. An empty disjunction is $0$.

The matrix-vector-hinted problem admits exponents $(a_2,a_3)$ at $\tau$ if
a single triple of restricted word RAM programs meets the phase bounds with
this output for every choice of $n,N,V,I,j$ and every allowed word width.

## Depends on

- [Phase access and timing on the restricted word RAM](phased-word-ram.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Natural-valued floor and ceiling](../../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)
- [OR/AND Boolean semiring](../../../../../ComputerScience/heuristic-search-and-planning/constraint-satisfaction-consistency-and-width/bool-semiring.md)
- [Row-major packing of a square matrix](../../../../../ComputerScience/cryptography/privacy-preserving-machine-learning/row-major.md)

## Proof depends on

None.

## Expansion

Locate the width and input layout, the rule for repeated column indices and
the output order in the definition of the matrix-vector hint.

## Sources

- Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), arXiv:2610.06783v1 (2026), §5.4, unrefereed preprint.
- Lean formalization, anthropics/formal-math at `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, [`AchievesMvHinted`, `3sum-apsp/PaperStatements.lean`, lines 3621–3694](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3621-L3694).
