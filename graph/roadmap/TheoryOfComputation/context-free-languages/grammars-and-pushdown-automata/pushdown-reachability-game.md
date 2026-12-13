# Pushdown reachability game

Take a deterministic real-time pushdown automaton whose configuration graph has no dead ends. Partition its control states between two players, Eve and Adam. A play starts at a given configuration. The owner of the current control state chooses an outgoing edge, and the play continues from its target. Eve wins an infinite play if it visits a final configuration, including a visit at the initial position. A final configuration has a final control state and only the bottom stack symbol.

A strategy chooses a legal move after each finite play ending at a configuration its player owns. It is winning from a given configuration if every play from there consistent with it is won by its player. A positional strategy depends only on the current configuration.

## Depends on

- [Configuration graph of a deterministic real-time pushdown automaton](real-time-pushdown-configuration-graph.md)
- [Arenas, strategies and memory structures](../../omega-automata-and-games/muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md)

## Proof depends on

None.

## Sources

- A. Carayol and O. Serre, [“Marking shortest paths on pushdown graphs does not preserve MSO decidability”](https://doi.org/10.1016/j.ipl.2016.04.015), *Information Processing Letters* 116 (2016), 638–643; [arXiv:1510.04000v2](https://arxiv.org/abs/1510.04000v2), §4, pp. 9–10 (ownership, plays, objective and strategies).
