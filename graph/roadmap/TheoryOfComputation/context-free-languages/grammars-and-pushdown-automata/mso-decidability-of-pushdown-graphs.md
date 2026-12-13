# Decidability of the MSO theory of an unmarked pushdown graph

For every deterministic real-time pushdown automaton $\mathcal P$, the monadic second-order theory of its configuration graph $G_{\mathcal P}$ is decidable (Muller and Schupp). Given a sentence with one binary edge relation for each input letter and with set variables ranging over subsets of the configurations, one can decide whether the sentence is true in $G_{\mathcal P}$. The graph here has the original edge labels, not labels recording distances to a final configuration.

## Expansion

One proof uses a presentation of the pushdown graph by an MSO interpretation in the full binary tree. Such an interpretation permits sentences about the graph to be translated to tree sentences; Rabin's theorem decides the latter. The proof prerequisite to isolate is the interpretation and its sentence translation for the labelled configuration graph.

## Depends on

- [Configuration graph of a deterministic real-time pushdown automaton](real-time-pushdown-configuration-graph.md)
- [MSO theory of an edge-labelled graph](mso-theory-of-an-edge-labelled-graph.md)

## Proof depends on

- [Rabin's tree theorem](../../omega-automata-and-games/automata-on-infinite-trees/rabin-s-tree-theorem.md)

## Sources

- D. E. Muller and P. E. Schupp, “The theory of ends, pushdown automata, and second-order logic”, *Theoretical Computer Science* 37 (1985), 51–75. The configuration-graph formulation is Theorem 1, §2.2, of A. Carayol and O. Serre, [“Marking shortest paths on pushdown graphs does not preserve MSO decidability”](https://doi.org/10.1016/j.ipl.2016.04.015), *Information Processing Letters* 116 (2016), 638–643 ([arXiv:1510.04000v2](https://arxiv.org/abs/1510.04000v2), p. 6).
- V. Penelle, [“Rewriting Higher-Order Stack Trees”](https://doi.org/10.1007/s00224-017-9769-6), *Theory of Computing Systems* 61 (2017), 536–580, §1, opening two paragraphs (binary-tree interpretations of pushdown graphs and preservation of MSO decidability).
