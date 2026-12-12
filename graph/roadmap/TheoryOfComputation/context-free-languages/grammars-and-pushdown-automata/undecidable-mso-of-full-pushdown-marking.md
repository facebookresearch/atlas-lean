# A fully marked pushdown graph with undecidable MSO theory

There exists a deterministic real-time pushdown automaton $\mathcal P$ for which the fully marked graph $\widetilde G_{\mathcal P}$ has an undecidable monadic second-order theory. Its vertices are all configurations of $\mathcal P$. An original edge keeps its endpoints; its label is marked exactly when the edge decreases the distance to a final configuration. No algorithm decides, for every MSO sentence in this labelled-edge signature, whether it is true in this one graph.

## Proof sketch

Carayol and Serre construct the graph independently of the two-counter machine to be simulated. An MSO decision procedure for the graph, applied to the sentence encoding each machine's halting run, would decide the halting problem for two-counter machines with zero tests.

## Depends on

- [Full shortest-path marking](full-shortest-path-marking.md)
- [MSO theory of an edge-labelled graph](mso-theory-of-an-edge-labelled-graph.md)

## Proof depends on

- [Two-counter halting in one fully marked pushdown graph](two-counter-halting-in-a-fully-marked-graph.md)
- [Two-counter machines are universal](../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Related

For the stronger quantifier over selections that need not show every shortest first step, see [shortest-path selections and the even-configuration argument](shortest-path-selections-and-even-configurations.md).

## Sources

- A. Carayol and O. Serre, [“Marking shortest paths on pushdown graphs does not preserve MSO decidability”](https://doi.org/10.1016/j.ipl.2016.04.015), *Information Processing Letters* 116 (2016), 638–643; [arXiv:1510.04000v2](https://arxiv.org/abs/1510.04000v2), §3, Theorem 2 and its proof, pp. 6–8.
