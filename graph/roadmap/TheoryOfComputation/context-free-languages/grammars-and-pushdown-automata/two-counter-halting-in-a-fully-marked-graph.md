# Two-counter halting in one fully marked pushdown graph

There is a fixed deterministic real-time pushdown automaton $\mathcal P$ and an effective construction taking a two-counter machine $M$ with zero tests to an MSO sentence $\varphi_M$ such that

$$
\widetilde G_{\mathcal P}\models\varphi_M
\quad\Longleftrightarrow\quad
M\text{ halts from its initial configuration.}
$$

Here $\widetilde G_{\mathcal P}$ marks every edge that decreases the distance to a final configuration. The machine $M$ has finite control, two initially zero counters, unit increments and decrements, and branches testing whether a counter is zero. The input machine changes the sentence, not the graph.

## Proof sketch

The simulation reads the two counters from a stack of triples. Each push changes their values by the updates prescribed by the machine. The sentence follows a run, representing the machine's control states in MSO, reading updates from the pushes and checking its branches with the two MSO zero tests. It asks for a run reaching a halting state.

## Depends on

- [Full shortest-path marking](full-shortest-path-marking.md)
- [MSO theory of an edge-labelled graph](mso-theory-of-an-edge-labelled-graph.md)

## Proof depends on

- [Two counters encoded by a stack of triples](two-counters-encoded-by-a-stack-of-triples.md)

- [Zero tests in a fully marked pushdown graph](zero-tests-in-a-fully-marked-pushdown-graph.md)

## Sources

- A. Carayol and O. Serre, [“Marking shortest paths on pushdown graphs does not preserve MSO decidability”](https://doi.org/10.1016/j.ipl.2016.04.015), *Information Processing Letters* 116 (2016), 638–643; [arXiv:1510.04000v2](https://arxiv.org/abs/1510.04000v2), §3, proof of Theorem 2, pp. 6–8 (quantifier order, counter updates and halting-run sentence).
