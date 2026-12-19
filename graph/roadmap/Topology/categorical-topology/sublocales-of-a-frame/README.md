# Sublocales of a frame

Let $L$ be a frame, a complete lattice in which binary meets distribute over arbitrary joins. A sublocale is a subset $S$ of $L$ containing the meet of every subset of $S$, including the empty one, and containing $a\Rightarrow s$ for every $a\in L$ and $s\in S$. Here $a\Rightarrow s$ is the greatest $z$ with $z\wedge a\le s$.

## Idea

For example, the subset consisting only of the top element passes both tests: any meet of its elements is top, and implication into top is always top. The closure tests do not ask for arbitrary joins computed in the original frame.

## Statements

- [Closure under meets and Heyting implications (`Sublocale`)](closure-under-meets-and-heyting-implications.md)
