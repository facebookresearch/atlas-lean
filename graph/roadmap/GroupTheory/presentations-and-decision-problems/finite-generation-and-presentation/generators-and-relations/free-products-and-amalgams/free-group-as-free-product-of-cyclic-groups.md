# A free group is the free product of its infinite cyclic factors

Let $S$ be any set, including the empty set, and let $F(S)$ be the free group on $S$. There is a group isomorphism from $F(S)$ to the free product, indexed by $S$, of copies of the free group on one generator. It sends each free generator indexed by $s$ to the generator of the copy indexed by $s$.

## Sources

- Allen Hatcher, [*Algebraic Topology*, Chapter 1](https://pi.math.cornell.edu/~hatcher/AT/ATch1.pdf), Cambridge University Press (2002), §1.2, “Free Products of Groups”, p. 42, first full paragraph.
- Clara Löh, [*Geometric Group Theory*](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Universität Regensburg, version of July 29, 2022, §1.2, Example 1.2.5, p. 19 (ranks zero and one), and §1.3.2, Example 1.3.8, p. 34 (the decomposition into cyclic factors, with the rank-two example left to the reader).
- The Mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`freeGroupEquivCoprodI`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/CoprodI.lean#L933 "freeGroupEquivCoprodI").
