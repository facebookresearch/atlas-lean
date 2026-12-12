# From shortest-path selections to attractor-strategy markings

Specify the strategy markings quantified over in Carayol and Serre's Corollary 2. The corollary concerns a pushdown reachability game, an attractor strategy or any of its sub-strategies, and the MSO theory of the marked arena. The expansion must relate the moves marked in that game to the shortest-path selections on the witness graph without discarding the quantifier over sub-strategies.

## Proof sketch in the source

Eve owns every control state in the witness, so her winning region is exactly the set $W$ of configurations from which a final configuration is reachable. The attractor is obtained in stages, starting from the target, and the positional attractor moves lead toward it. The paper applies the marking results to this one-player case. To complete the expansion, specify the marked moves of a strategy and of a sub-strategy, and match their domains with the shortest-path selections.

## Depends on

- [Pushdown reachability game](pushdown-reachability-game.md)
- [MSO theory of an edge-labelled graph](mso-theory-of-an-edge-labelled-graph.md)

## Proof depends on

- [Rank to a final configuration](rank-to-a-final-configuration.md)
- [A fully marked pushdown graph with undecidable MSO theory](undecidable-mso-of-full-pushdown-marking.md)
- [Shortest-path selections and the even-configuration argument](shortest-path-selections-and-even-configurations.md)

## Sources

- A. Carayol and O. Serre, [“Marking shortest paths on pushdown graphs does not preserve MSO decidability”](https://doi.org/10.1016/j.ipl.2016.04.015), *Information Processing Letters* 116 (2016), 638–643; [arXiv:1510.04000v2](https://arxiv.org/abs/1510.04000v2), §4, pp. 9–10 (reachability game, the all-Eve attractor and Corollary 2).
