# A free group is the free product of its infinite cyclic factors

For a set $S$, let $F(S)$ be the free group on $S$. For each $s\in S$ take a copy of the free group on one letter, an infinite cyclic group. There is an isomorphism from $F(S)$ to the free product of these copies which sends $s$ to the distinguished generator of the factor indexed by $s$. The indexing set need not be finite; if it is empty, both groups are trivial.

## Sources

- Allen Hatcher, [*Algebraic Topology*, Chapter 1](https://pi.math.cornell.edu/~hatcher/AT/ATch1.pdf), Cambridge University Press (2002), §1.2, “Free Products of Groups”, p. 42, first full paragraph.
- Clara Löh, [*Geometric Group Theory*](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Universität Regensburg, version of July 29, 2022, §1.2, Example 1.2.5, p. 19, and §1.3.2, Example 1.3.8, p. 34.
- The Mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`freeGroupEquivCoprodI`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/CoprodI.lean#L933 "freeGroupEquivCoprodI").
