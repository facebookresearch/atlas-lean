# Vector-matrix-vector-hinted Boolean product specification

Fix real numbers $\tau_1,\tau_2,a_2,a_3,a_4$. For each positive integer $n$,
put $t_1=\lfloor n^{\tau_1}\rfloor$ and $t_2=\lfloor n^{\tau_2}\rfloor$.
The four input blocks, in order, are:

1. The dimensions $n,t_1,t_2$ and Boolean matrices $U,N,V$ of sizes
   $n\times t_1$, $n\times n$ and $t_2\times n$, respectively. Each matrix
   is stored by rows with one word, $0$ or $1$, per entry.
2. A list $I=(I_1,\ldots,I_{t_1})$ of row indices of $N$.
3. A list $J=(J_1,\ldots,J_{t_2})$ of column indices of $N$.
4. A row index $i$ of $U$ and a column index $j$ of $V$.

Both lists may contain repetitions. At position $(h,q)$ the selected matrix
has entry $N_{I_h,J_q}$. The answer occupies one word immediately after the
last input word. Its value is the bit

$$
\bigvee_{h=1}^{t_1}\bigvee_{q=1}^{t_2}
  (U_{ih}\wedge N_{I_h,J_q}\wedge V_{qj}).
$$

An empty disjunction is $0$. The vector-matrix-vector-hinted problem admits
exponents $(a_2,a_3,a_4)$ at $(\tau_1,\tau_2)$ if a single tuple of four
restricted word RAM programs meets the phase bounds with this output for
every choice of $n,U,N,V,I,J,i,j$ and every allowed word width.

## Depends on

- [Phase access and timing on the restricted word RAM](phased-word-ram.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Natural-valued floor and ceiling](../../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)
- [OR/AND Boolean semiring](../../../../../ComputerScience/heuristic-search-and-planning/constraint-satisfaction-consistency-and-width/bool-semiring.md)
- [Row-major packing of a square matrix](../../../../../ComputerScience/cryptography/privacy-preserving-machine-learning/row-major.md)

## Proof depends on

None.

## Expansion

Locate the two widths, the order of the four blocks, the treatment of repeated
row and column indices and the single-bit output in the hint definition.

## Sources

- Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), arXiv:2610.06783v1 (2026), §5.4, unrefereed preprint.
- Lean formalization, anthropics/formal-math at `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, [`AchievesUMvHinted`, `3sum-apsp/PaperStatements.lean`, lines 3621–3694](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3621-L3694).
