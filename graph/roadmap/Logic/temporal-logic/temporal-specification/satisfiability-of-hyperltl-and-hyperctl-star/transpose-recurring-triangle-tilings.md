# Transposition exchanges row and column recurrence in triangular tilings

For an instance $(C,\mathcal T,\tau_0)$ of recurring tiling below the diagonal, define $\tau^\top$ by $(\tau^\top(E),\tau^\top(W),\tau^\top(N),\tau^\top(S))=(\tau(N),\tau(S),\tau(E),\tau(W))$. The instance is positive if and only if the region $\{(i,j)\in\mathbb N^2:i\le j\}$ has a tiling by $\{\tau^\top:\tau\in\mathcal T\}$ with $\tau_0^\top$ in every column. Here the same east–west and north–south matching rules apply to pairs of cells in the region, and the column condition means that for every $i$ some $j\ge i$ has tile $\tau_0^\top$. The correspondence sends a tiling $f$ below the diagonal to the tiling $g(j,i)=f(i,j)^\top$ above it.

## Depends on

- [Recurring tiling below the diagonal](recurring-tiling-below-diagonal.md)

## Proof depends on

None.

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", Logical Methods in Computer Science 21(1), 2025, article 3, doi:10.46298/lmcs-21(1:3)2025, arXiv:2303.16699v5, Theorem 3.4, footnote 4, p. 3:9.
