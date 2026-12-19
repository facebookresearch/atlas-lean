# Effective finite obstructions for rhombus tileability

Fix a rhombus subshift $X$ given by a computable enumeration of forbidden patterns. For an input colored tileset $T$, specify a computable sequence of finite tests such that some test fails if and only if no matching $T$-tiling has color-erasure in $X$. This is the effective witness needed for the upper bound; it does not require listing patches of every exact Euclidean radius for an arbitrary fixed shapeset.

## Depends on

- [The domino problem on a rhombus subshift](domino-problem-on-a-rhombus-subshift.md)

## Proof depends on

- [A rhombus tiling exists exactly when every disk test succeeds](rhombus-tiling-iff-all-disk-tests.md)

## Expansion

Remark 17 below gives a sufficient hypothesis for a patch test: a terminating algorithm supplies the finite list of locally allowed central patterns at each radius. Given such lists, the test tries their possible colorings and rejects if none is valid. For the upper bound stated from a computable list of forbidden patterns alone, the remaining task is to justify an effective finite test from that presentation. The listing algorithm is a hypothesis of this criterion, not an additional input to the domino problem.

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and C. Noûs, [“The Domino Problem Is Undecidable on Every Rhombus Subshift”](https://doi.org/10.1007/978-3-031-33264-7_9), DLT 2023, LNCS 13911, pp. 100–112; §2.3, Definition 9, and §3.1, Lemma 15 and Proposition 16 of [arXiv:2302.12086v1](https://arxiv.org/abs/2302.12086v1).
- B. Hellouin de Menibus, V. H. Lutfalla and P. Vanier, [“Decision problems on geometric tilings”](https://doi.org/10.1016/j.tcs.2026.115756), *Theoretical Computer Science* 1067, 115756 (2026); §3.3, Remark 17 of [arXiv:2409.11739v2](https://arxiv.org/abs/2409.11739v2).
