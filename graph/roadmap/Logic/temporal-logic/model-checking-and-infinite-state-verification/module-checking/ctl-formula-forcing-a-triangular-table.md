# A CTL formula that forces a triangular table

There is an algorithm that constructs from a [triangular rule](triangular-tables-with-a-left-marker-and-right-blanks.md) $\mathcal N$ with set of letters $\Lambda$ a formula $\psi_{\mathcal N}$ of the fragment $\mathrm{CTL}(\mathbf{EF}, \mathbf{EX}, \mathbf{AG}, \mathbf{AX})$ such that the following are equivalent for the [open pushdown system](pushdown-system-reading-rows-from-its-stack.md) $\mathcal S_\Lambda$:

1. some strategy tree of the module $\mathcal M_{\mathcal S_\Lambda}$ satisfies $\psi_{\mathcal N}$;
2. the table of $\mathcal N$ avoids the forbidden letters.

## Depends on

- [Module checking](module-checking.md)
- [CTL formulas](../../computation-tree-logic/formula.md)
- [Triangular tables with a left marker and right blanks](triangular-tables-with-a-left-marker-and-right-blanks.md)
- [An open pushdown system that reads rows of letters from its stack](pushdown-system-reading-rows-from-its-stack.md)

## Proof depends on

- [Strategy trees of the row-reading pushdown system encode triangles of letters](strategy-trees-encode-triangles-of-letters.md)

## Expansion

A good expansion splits the formula into the condition $\chi_\Lambda$ of the page on strategy trees, the first row, the last letter of each row, the letter at a marked position as a function of the three letters around this position in the row before, and the absence of forbidden letters, and proves for each part what it says about the triangle of a strategy tree.

## Sources

- L. Bozzelli, *New results on pushdown module checking with imperfect information*, in GandALF 2011, Electronic Proceedings in Theoretical Computer Science 54 (2011), 162–177, <https://doi.org/10.4204/EPTCS.54.12>, Section 4.1, in the numbering of arXiv:1106.1239v1 (not read; unverified), for the use of positions that the environment cannot see in a reduction to pushdown module checking.

The main result is derived here.
