# Counting variable positions by terminal chains

The counting step in Proposition 17 concerns a shortest solution $h$ of a regular-ordered word equation $\alpha=\beta$: the variables occur at most once on each side, and those on both sides have the same order. Shortest refers to the length of the common word $h(\alpha)=h(\beta)$, with empty variable images allowed.

There are two parts to the count. First, cover the offsets in variable images by chains with a terminal at an endpoint and bound the number of chains using the terminal occurrences in $\alpha\beta$. In this count a chain and its dual describe the same path from opposite ends. Second, use the variable order and the exclusion of squares in chain-words to show that a chain meets each variable in at most one position. An expansion should distinguish coverage and counting from this restriction on visits within a single chain.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Chain-words of a quadratic word-equation solution](quadratic-solution-chain-word.md)

## Proof depends on

- [A regular equation is quadratic](../is-quadratic-2.md)
- [A terminal-free position class can be erased](terminal-free-position-class-erasure.md)
- [A square in a chain-word gives a shorter solution](chain-word-square-shortens-solution.md)

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, [“The Hardness of Solving Simple Word Equations”](https://doi.org/10.4230/LIPIcs.MFCS.2017.18), MFCS 2017, §4, pp. 18:8–9 (terminal endpoints and the count of sequences) and p. 18:11 (proof of Proposition 17).
- The same authors, [“Upper Bounds on the Length of Minimal Solutions to Certain Quadratic Word Equations”](https://doi.org/10.4230/LIPIcs.MFCS.2019.44), MFCS 2019, §3, Remarks 7–9, p. 44:7 (coverage, dual chains and regular equations).
