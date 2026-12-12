# Tree automata with equality constraints

A transition can compare two whole subtrees of its input, not just their root labels or the states assigned by a run. On ranked trees the positions it may compare matter: emptiness is undecidable for unrestricted subterm tests but decidable for the sibling tests of Bogaert and Tison, where both addresses are single child indices.

- [Equality and disequality tests at positions in a term](subterm-position-tests.md)
- [Ranked tree automata with equality and disequality constraints](guarded-ranked-tree-automata.md)
- [Encoding a sequence of Post tiles as a ranked tree](post-tile-sequence-trees.md)
- [Recognizing Post correspondences with subterm constraints](recognizing-post-correspondences.md)
- [Undecidability of emptiness for ranked tree automata with subterm constraints](undecidability-of-ranked-automaton-emptiness.md)

On unranked trees a node can have arbitrarily many children. Karianto and Löding use monadic second-order formulas on the word of child states to select pairs of siblings to compare. For this model Löding and Wong prove that even in the nondeterministic case emptiness is decidable, whereas universality is not.

- [Universality of unranked tree automata with sibling constraints is undecidable](universality-of-unranked-tree-automata-with.md)

Reduction automata impose a different restriction: the target state of each rule is at least as large as every child state in a fixed ordering, and strictly larger than each if the guard tests equality. For complete deterministic reduction automata emptiness is decidable; for nondeterministic reduction automata it is not. The latter proof encodes a two-counter machine computation, rather than a sequence of Post tiles.

## Sources

- H. Comon et al., [*Tree Automata Techniques and Applications*](https://florent-jacquemard.github.io/files/tata.pdf), November 18, 2008, §§4.2–4.4: Theorem 4.2.10 (unrestricted tests); §4.3.1 and Theorems 4.3.5–4.3.6 (siblings); §4.4.1 and Theorems 4.4.5 and 4.4.7 (reduction automata). See also the historical notes in §4.7.
- B. Bogaert and S. Tison, [“Equality and disequality constraints on direct subterms in tree automata”](https://doi.org/10.1007/3-540-55210-3_181), STACS 1992, LNCS 577, pp. 159–171. The ranked sibling model and its emptiness results are presented in Comon et al., §4.3.
- C. Löding and K. Wong, [“On Nondeterministic Unranked Tree Automata with Sibling Constraints”](https://doi.org/10.4230/LIPIcs.FSTTCS.2009.2328), FSTTCS 2009, §1, pp. 311–312, §2 and Theorems 1 and 8. Their references [3] and [8] credit Caron, Comon, Coquidé, Dauchet and Jacquemard and Dauchet, Caron and Coquidé for work on reduction automata; [12] credits Karianto and Löding for the unranked sibling model.
