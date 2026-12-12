# Boundary step for a violated halfspace

Let $S \subseteq \mathbb{R}^d$ be convex, let
`old` be the unique maximizer of $c \cdot x$ on $S$, and suppose $b < a \cdot \mathrm{old}$.
If `new` is a feasible maximizer of the same objective over $S \cap \{x \mid a \cdot x \le b\}$,
then $a \cdot \mathrm{new} = b$. The new maximizer is supplied, not assumed unique.

## Sources

- David M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020, Lecture 7, p. 47, the segment argument in the unnumbered incremental LP lemma.
