# Chain-words of a quadratic word-equation solution

Let $\alpha=\beta$ be a word equation with nonempty sides over disjoint sets of constants and variables. Suppose that each variable occurs at most twice in $\alpha\beta$. Let $h$ be a substitution fixing the constants, with common solution word $h(\alpha)=h(\beta)$; variable images may be empty.

A relative position $(x,i,d)$ records the $d$-th letter in the image of the $i$-th occurrence of the symbol $x$. Occurrences of $x$ are numbered from left to right in $\alpha\beta$, starting at $1$, and $1\le d\le |h(x)|$. Its *neighbour* is the position on the opposite side that gives the same index in the solution word.

Start a chain at a terminal position or at a position of a variable occurring only once, and take its neighbour as the second position. From then on, stop at a terminal or a variable occurring only once. At a twice-occurring variable, go to the same offset in its other occurrence and take the neighbour of that position as the next entry of the chain.

The *chain-word* of a chain $r_1,\ldots,r_m$ is the word of pairs $(x,i)$ obtained from $r_2,\ldots,r_{m-1}$ by dropping the offsets $d$. Neither endpoint contributes a letter.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Equivalence classes of positions in a word-equation solution](solution-position-classes.md)

## Proof depends on

None.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, [“The Hardness of Solving Simple Word Equations”](https://doi.org/10.4230/LIPIcs.MFCS.2017.18), MFCS 2017, §2, pp. 18:4–5 (equations, substitutions and quadraticity), and §4, p. 18:9 (positions, occurrence indices and the sequence starting at a position).
- The same authors, [“Upper Bounds on the Length of Minimal Solutions to Certain Quadratic Word Equations”](https://doi.org/10.4230/LIPIcs.MFCS.2019.44), MFCS 2019, §3, pp. 44:5–7, especially Definitions 6 and 10 (chain-sequence and chain-word).
