# The effective rhombus domino problem is co-computably enumerable

Let $X$ be an edge-to-edge rhombus subshift on a fixed finite shapeset, defined by a computable enumeration of forbidden patterns. The set of finite colored tilesets that admit a matching plane tiling whose color-erasure belongs to $X$ is in $\Pi^0_1$: there is an algorithm that halts exactly on the negative instances. Nonemptiness of $X$ is not required for this upper bound.

## Depends on

- [The domino problem on a rhombus subshift](domino-problem-on-a-rhombus-subshift.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [A rhombus tiling exists exactly when every disk test succeeds](rhombus-tiling-iff-all-disk-tests.md)
- [Effective finite obstructions for rhombus tileability](effective-enumeration-of-disk-patches.md)

## Expansion

The source tests finite patches against initial segments of the forbidden patterns. The disk criterion explains why a failed test witnesses nonexistence and why a negative instance eventually has such a witness. Obtaining an effective finite test from the given presentation is a separate proof obligation. With an enumeration of forbidden patterns supplied as an oracle, the source gives the corresponding upper bound relative to that oracle; it does not give relative hardness.

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and C. Noûs, [“The Domino Problem Is Undecidable on Every Rhombus Subshift”](https://doi.org/10.1007/978-3-031-33264-7_9), DLT 2023, LNCS 13911, pp. 100–112; §3.1, Proposition 16 and the remark immediately following its statement; §3.3, Remark 29 of [arXiv:2302.12086v1](https://arxiv.org/abs/2302.12086v1).
