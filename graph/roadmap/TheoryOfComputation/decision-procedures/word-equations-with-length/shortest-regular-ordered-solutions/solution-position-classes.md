# Equivalence classes of positions in a word-equation solution

Let $h$ be a solution of a word equation $\alpha=\beta$ with nonempty sides over disjoint alphabets of variables and constants. The substitution $h$ fixes the constants and may erase variables. A relative position $(x,i,d)$ denotes the $d$-th letter of the image of the $i$-th occurrence of $x$ in $\alpha\beta$, where occurrences of each symbol are numbered from left to right starting at $1$ and $1\le d\le |h(x)|$.

Two distinct relative positions are *neighbours* if they give the same index in the common word $h(\alpha)=h(\beta)$, one on each side. They are *siblings* if they have the same symbol $x$ and offset $d$, but different occurrence numbers. The position classes of $h$ are the equivalence classes for the reflexive transitive closure of these two symmetric relations taken together. A terminal position is one whose symbol is a constant.

## Depends on

- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

None.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, [“The Hardness of Solving Simple Word Equations”](https://doi.org/10.4230/LIPIcs.MFCS.2017.18), MFCS 2017, §2, p. 18:4, and §4, pp. 18:8–9 (position classes and occurrence indices).
- The same authors, [“Upper Bounds on the Length of Minimal Solutions to Certain Quadratic Word Equations”](https://doi.org/10.4230/LIPIcs.MFCS.2019.44), MFCS 2019, §3, pp. 44:5–6, “Positions in a Solution” and “Neighbours and Siblings” (the relation preceding Remark 4).
