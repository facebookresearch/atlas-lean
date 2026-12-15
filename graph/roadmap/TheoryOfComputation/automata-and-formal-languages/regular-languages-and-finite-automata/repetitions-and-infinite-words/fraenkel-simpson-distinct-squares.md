# Fraenkel–Simpson bound on distinct squares

A word of length n contains at most two n distinct square factors.

**Theorem (Fraenkel and Simpson, 1998).** A *square* is a word of the form $uu$ with $u$ nonempty. For every word $w$ of length $n$ over any alphabet, the number of distinct words that are square factors of $w$ is at most $2n$.

## Expansion

Assign each distinct square factor to the starting position of its rightmost occurrence in $w$. The key lemma (Crochemore–Rytter three squares lemma) states that if three squares $uu$, $vv$, $ww$ with $|u| < |v| < |w|$ and primitive roots all have their rightmost occurrences starting at the same position, then $|w| \ge |u| + |v|$; Fraenkel and Simpson strengthen it to show that at most two distinct squares have their rightmost occurrence starting at any position, which gives at most $2n$ distinct squares.

Key unstated prerequisites needed before this node is ready for formalization:

- Squares and primitively rooted squares
- Rightmost occurrences of factors
- The three squares lemma and periodicity arguments

## Depends on

- [Square-free finite word](../../../../Combinatorics/combinatorics-on-words/repetitions-in-words/square-free-words/is-square-free-word.md)

## Proof depends on

- [Square-free finite word](../../../../Combinatorics/combinatorics-on-words/repetitions-in-words/square-free-words/is-square-free-word.md)
- [Periodicity lemma of Fine and Wilf](../../../decision-procedures/word-equation-algorithms/systems-of-equations/fine-and-wilf-periodicity-lemma.md)

## Sources

- A. S. Fraenkel and J. Simpson, "How many squares can a string contain?", *Journal of Combinatorial Theory, Series A* 82 (1998), 112–120, [https://doi.org/10.1006/jcta.1997.2843](https://doi.org/10.1006/jcta.1997.2843) (main theorem).
