# A filled Hex board has a crossing

On the standard rhombus of $(n+1)\times(n+1)$ cells,
colour every cell blue (`true`) or yellow (`false`). There is a chain of adjacent blue cells from
the left to the
right side or a chain of adjacent yellow cells from the bottom to the top. The four sides
represent the precoloured boundary segments in cyclic order. This is an existence statement;
it neither assumes a move order nor asserts a first-player strategy.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft of 13 December 2016, Theorem 1.2.6, p. 23, asserts existence of a same-color crossing for a filled standard board with nonempty interior and two boundary segments of each color. The coordinate statement with left–right and bottom–top chains, including the one-cell case with a zero-step chain, is proved here.
