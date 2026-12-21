# Improved block compression in linear bit space

Let $U=V$ be a word equation represented in $m$ bits, with a fixed uniquely decodable code for its symbols. Jeż's `BlockCompImp` replaces the numerical guesses of popped block lengths in basic block compression by the following operations:

1. Guess a prefix-suffix structure and a partition of the parametrized visible blocks. Form the block-length system and proceed only if its nondeterministic feasibility test accepts.
2. Expose the boundary blocks of each variable $X$. For a one-block value replace $X$ by $a_X^{x_X}$, where $a_X$ is its letter and $x_X$ its length parameter. Otherwise replace $X$ by $a_X^{x_X} X b_X^{y_X}$, using the first and last letters $a_X,b_X$ and their block lengths $x_X,y_X$. Guess whether the residual value is empty and delete the residual $X$ if so. Make each choice once per variable and apply it at every occurrence. The powers remain symbolic.
3. Replace each indexed block exposed by the cut with the fresh letter assigned to its part of the partition. Different parts get distinct letters.

This procedure has the following properties:

- **Soundness.** For any choices yielding an equation $U'=V'$, if that equation has a solution then $U=V$ has a solution.
- **Completeness.** For each solution $S$ nonerasing on the occurring variables, some choices yield the same equation, up to renaming letters, as basic block compression guided by $S$. Take the boundary data from $S$, group together exactly the visible blocks of the same letter and length, and remove precisely the variables with empty residual value. Up to the same renaming, the output has a solution whose common word is the block compression of $S(U)$.
- **Space.** The operation can be implemented nondeterministically in $O(m)$ bits, measured against the current equation, not the original input to the whole run.

## Depends on

- [The system of equations for visible block lengths](block-length-system.md)
- [Recompression algorithm for word equations](../recompression/recompression.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Recompression operations are sound](../recompression/recompression-operations-are-sound.md)
- [The block-length system is small](block-length-system-is-small.md)
- [The unique block-length system coherent with a solution](coherent-block-length-system.md)
- [Checking small linear Diophantine systems in linear space](small-diophantine-systems-in-linear-space.md)

## Expansion

Separate the correspondence between visible and exposed blocks under the symbolic cut (Algorithm 10 and Lemma 17) from the correctness of basic block compression (Lemma 8). For soundness, the proof of Lemma 18 uses a feasible assignment to interpret the symbolic powers. For completeness it compares the replacements on the two equations using the partition induced by the given solution.

## Sources

- Artur Jeż, [*Recompression: a simple and powerful technique for word equations*](https://arxiv.org/abs/1203.3705v3), [author-listed manuscript of the Journal of the ACM paper](https://ii.uni.wroc.pl/~aje/#publications), arXiv:1203.3705v3 (2014), §2, pp. 7–10, Algorithms 2, 5 and 6 and Lemma 8; §4, pp. 16–18, Algorithms 9–11 and Lemmas 16–18 with their proofs.
- Artur Jeż, [*Word Equations in Nondeterministic Linear Space*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol080-icalp2017/LIPIcs.ICALP.2017.95/LIPIcs.ICALP.2017.95.pdf), ICALP 2017, §2, pp. 95:2–95:4, coding convention, Lemma 1, discussion of block compression in small space and Lemma 5.
