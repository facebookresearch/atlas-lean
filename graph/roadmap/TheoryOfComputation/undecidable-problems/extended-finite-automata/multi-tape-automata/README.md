# Multi-tape automata

Multi-tape automata read several infinite words in parallel, consuming nonempty words of possibly different lengths on each tape.
Whether a state accepts every configuration, and whether it has a universal prefix, are undecidable already for two tapes and three
states; through graph-directed iterated function systems these give undecidable topological properties of self-affine sets.

- [Multi-tape automata on infinite words](multi-tape-automata-on-infinite-words.md)
- [Spelling an infinite word](spells.md)
- [Runs](is-run.md)
- [`q`-acceptance](is-accepted.md)
- [Universal states](is-universal.md)
- [Finite prefix before an infinite continuation](append-stream.md)
- [Universal prefixes](is-universal-prefix.md)
- [The automaton of Example 2.4](separating-automaton.md)
- [A universal prefix without a universal state](universal-prefix-and-not-is-universal-se.md)
- [The prefix Post correspondence problem](prefix-post-correspondence.md)
- [Post’s normal-system reduction for nonempty dominoes](post-normal-system-reduction.md)
- [Binary Post correspondence with nonempty words is undecidable](nonempty-binary-post-correspondence-undecidable.md)
- [The prefix Post correspondence problem is undecidable](prefix-post-correspondence-undecidable.md)
- [The three-state automaton of a prefix correspondence instance](prefix-correspondence-automaton.md)
- [A prefix correspondence solution is equivalent to nonuniversality of the start state](prefix-solution-iff-nonuniversal.md)
- [State universality is undecidable already for two tapes and three states](state-universality-undecidable.md)
- [Existence of a universal prefix for a multi-tape automaton is undecidable](existence-of-a-universal-prefix-for-a-multi-tape.md)

Jolivet and Kari apply the state-universality theorem to graph-directed iterated function systems. They prove that no algorithm decides, given such a system of rational affine contractions and a designated state, whether its attractor equals the whole unit cube. This remains undecidable in dimension two with three states.

## Sources

- T. Jolivet and J. Kari, [“Undecidable properties of self-affine sets and multi-tape automata”](https://doi.org/10.1007/978-3-662-44522-8_30), *MFCS 2014*, LNCS 8634, pp. 352–364; [arXiv:1401.0705v2](https://arxiv.org/abs/1401.0705v2), Proposition 3.7(1) and Theorem 4.1.
