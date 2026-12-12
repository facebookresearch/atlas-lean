# Grammars, parsing and pushdown automata

Grammar basics and derivation forests, Chomsky and Greibach normal forms, ε- and unit-production elimination, CYK and Earley recognizers, leftmost derivations and (inherent) ambiguity, pushdown automata, deterministic context-free languages, and the grammar–PDA equivalence.

- [Context-free grammars](context-free-grammars/README.md)
- [A seven-rule compositional fragment](a-frozen-seven-rule-compositional-fragment/README.md)
- [Ambiguity of context-free grammars](ambiguity-of-context-free-grammars/README.md)
- [Earley parser](earley-parser/README.md)
- [Elimination of empty and unit productions](elimination-of-empty-and-unit-productions/README.md)
- [Chomsky normal form](chomsky-normal-form/README.md)
- [CYK algorithm](cyk-algorithm/README.md)
- [Greibach normal form](greibach-normal-form/README.md)
- [Independent branch choices at finite binary addresses](independent-branch-choices-at-finite-binary-addr/README.md)
- [Meanings of the two fragment parses](meanings-of-the-two-fragment-parses/README.md)
- [Probabilistic context-free grammars: the inside recurrence](probabilistic-context-free-grammars-the-inside-r/README.md)
- [Pushdown automata](pushdown-automata/README.md)
- [Pushdown automata and context-free grammars](pushdown-automata-and-context-free-grammars/README.md)
- [Terminal-word coding of encoded context-free grammars](terminal-word-coding-of-encoded-context-free-gra/README.md)
- [Deterministic context-free languages](deterministic-context-free-languages/README.md)
- [Regular languages over a finite alphabet are context-free](is-context-free.md)
- [Context-free languages](context-free-languages.md)
- [Tree equivalence of higher-order recursion schemes](equivalence-of-higher-order-recursion-schemes.md)

## Shortest paths on pushdown graphs

Muller and Schupp's decidability theorem is about the original edge labels. Carayol and Serre exhibit a pushdown graph on which marking **all** shortest first steps toward a final configuration makes the MSO theory undecidable. The stack represents two counters; the marks reveal when a counter is zero.

- [Configuration graph of a deterministic real-time pushdown automaton](real-time-pushdown-configuration-graph.md)
- [MSO theory of an edge-labelled graph](mso-theory-of-an-edge-labelled-graph.md)
- [Decidability of the MSO theory of an unmarked pushdown graph](mso-decidability-of-pushdown-graphs.md)
- [Rank of a pushdown configuration relative to the final configurations](rank-to-a-final-configuration.md)
- [Full shortest-path marking of a pushdown graph](full-shortest-path-marking.md)
- [Two counters encoded by a stack of triples](two-counters-encoded-by-a-stack-of-triples.md)
- [Zero tests in a fully marked pushdown graph](zero-tests-in-a-fully-marked-pushdown-graph.md)
- [Two-counter halting in one fully marked pushdown graph](two-counter-halting-in-a-fully-marked-graph.md)
- [A fully marked pushdown graph with undecidable MSO theory](undecidable-mso-of-full-pushdown-marking.md)

[Carayol and Serre](https://doi.org/10.1016/j.ipl.2016.04.015) also consider markings that may hide a tie. In [arXiv:1510.04000v2](https://arxiv.org/abs/1510.04000v2), Theorem 3 states undecidability for every well-formed marking of one witness. Section 4 combines this with Muller and Schupp's theorem to exclude pushdown presentations of those marked graphs (Corollary 1), and applies the construction to markings by attractor strategies or their sub-strategies (Corollary 2). The authors contrast the winning strategies constructed by Walukiewicz and by Serre: their markings remain pushdown graphs, so on the witness game those strategies are not attractor strategies.

- [Shortest-path selections and the even-configuration argument](shortest-path-selections-and-even-configurations.md)
- [Pushdown reachability game](pushdown-reachability-game.md)
- [From shortest-path selections to attractor-strategy markings](attractor-strategy-markings-on-pushdown-games.md)
