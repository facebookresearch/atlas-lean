# Nim and Rims in heap coordinates

A position lists the sizes of the groups of uncovered
dots separated by the loops in Rims. A move removes at least one dot from one group; its remaining
dots may be divided into two groups. With splitting disabled this is Nim. Empty piles are inert,
and a player without a move loses.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft of 13 December 2016, Example 1.1.13 and the discussion preceding Theorem 1.1.14, pp. 18–19, interpret planar Rims as decreasing a heap and optionally splitting its remainder. The list update, split flag and treatment of zero piles are conventions defined here; no planar realization theorem is formalized here.
