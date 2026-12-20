# The hooked-square code of a Post correspondence instance

Let $P=((x_i,y_i))_{i=1}^k$ be a Post correspondence instance over a finite alphabet $A$ of $p$ letters. Both words in each pair are nonempty, and $x_i\ne y_i$ for each $i$. A solution is a sequence $i_1,\ldots,i_n$ of indices, with $n\geq 2$, for which the concatenated upper and lower words agree.

Moczurad defines $X(P)$ by the **basic figures** drawn in Figure 8 and the **annex figures** drawn in Figure 9, for both the $x$ and the $y$ parts of $P$. Its directed figures use ordinary catenation, without merging, and the single cell label $a$. Letters and indices are encoded by *hook heights*, not by cell labels.

- Assign distinct heights from $1$ to $h=5k+p+7$ to the following symbols: five index symbols $x_i,y_i,e_{x_i},e_{y_i},I_i$ for each $i$; the $p$ letters of $A$; and $x,y,x',y',b_x,b_y,e$. The index symbols here name heights, not words.
- For each word on each side, take the three rows of hooked squares in Figure 8: one basic figure for the beginning of a solution, one for the middle and one for the end. The northern hooks spell the word. The first two figures run from west to east, and the last from west to south. In the end basic figure for $x_i$ (the bottom row of Figure 8), the displayed interior square has south hook $x'$. For a lower word use the $y$ symbols in place of the $x$ symbols.
- Include the individual annex squares of Figure 9 with the hook heights and directions shown there, and their $y$ counterparts. The four groups pass information from north to south, north to west, east to west, or not at all.

## Depends on

- [The Post correspondence problem](../../post-correspondence-problem/pcp.md)
- [Instances with nonempty words](../../post-correspondence-problem/nonempty-words.md)
- [Directed hooked squares](directed-hooked-squares.md)
- [Directed figures and decipherable directed figure codes](directed-figures-and-decipherable-directed-figur.md)

## Proof depends on

This definition has no proof prerequisites.

## Sources

- Włodzimierz Moczurad, [“Decidability of multiset, set and numerically decipherable directed figure codes”](https://doi.org/10.23638/DMTCS-19-1-11), *DMTCS* 19(1), no. 11 (2017), §4.2, pp. 19–20, the set of hook heights and [Figures 8–9](https://arxiv.org/pdf/1604.02167v3#page=19).
