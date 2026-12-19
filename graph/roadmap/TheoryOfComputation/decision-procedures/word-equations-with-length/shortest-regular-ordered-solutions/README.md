# Shortest solutions of regular-ordered word equations

Let $\alpha=\beta$ be a word equation with nonempty sides of total length $n=|\alpha|+|\beta|$. Suppose each variable occurs at most once on each side and the shared variables occur in the same order. If $h$ minimizes the length of the common solution word among all solutions, allowing empty variable images, then $|h(x)|<n$ for each variable $x$ occurring in the equation.

## Idea

Compare the two copies of the solution word one letter at a time. A letter aligned with a variable fixes an offset in that variable's image. Following the offset to its other occurrence and reading across again gives a chain. A repeated block of occurrence labels in the chain lets one cut out a factor and obtain a shorter solution. In a shortest regular-ordered solution each chain meets a given variable at most once; the terminal occurrences bound the number of chains needed to cover its offsets.

The linear scale is attained by $wcx=xcw$: if $w$ uses only $a,b$ and $c$ is a third letter, a shortest solution maps $x$ to $w$. The occurrence restriction matters: ordered non-cross equations with three occurrences per variable can have exponentially long shortest solutions.

## Statements

- [Linear bound on variable images in shortest regular-ordered solutions](regular-ordered-variable-image-bound.md) — the main result.
- [Quadratic bound on the shortest regular-ordered solution word](regular-ordered-solution-word-bound.md) — the consequence for the length of an entire evaluated side.
- [Equivalence classes of positions in a word-equation solution](solution-position-classes.md) — which positions must carry the same letter.
- [A terminal-free position class can be erased](terminal-free-position-class-erasure.md) — why a shortest solution needs terminal anchors.
- [Chain-words of a quadratic word-equation solution](quadratic-solution-chain-word.md) — the order in which variable occurrences are visited.
- [Cutting a repeated block from a position chain](position-chain-factor-deletion.md) — the offset and deletion steps of the shortening proof.
- [A square in a chain-word gives a shorter solution](chain-word-square-shortens-solution.md) — which repetitions shortest solutions exclude.
- [Counting variable positions by terminal chains](counting-variable-positions-by-terminal-chains.md) — the counting step in the proof of the linear bound.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, [“The Hardness of Solving Simple Word Equations”](https://doi.org/10.4230/LIPIcs.MFCS.2017.18), MFCS 2017, §2, Proposition 2; §4, Lemma 14, Proposition 17 and the paragraph before Theorem 18, pp. 18:8–11.
- The same authors, [“Upper Bounds on the Length of Minimal Solutions to Certain Quadratic Word Equations”](https://doi.org/10.4230/LIPIcs.MFCS.2019.44), MFCS 2019, §3, Definitions 6 and 10 and Lemma 11, pp. 44:6–7.
