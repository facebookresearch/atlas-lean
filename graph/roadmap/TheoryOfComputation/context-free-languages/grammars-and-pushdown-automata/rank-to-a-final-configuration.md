# Rank of a pushdown configuration relative to the final configurations

In the configuration graph of a deterministic real-time pushdown automaton, let $W_0$ be the set of final configurations: those with just the bottom symbol on the stack and a final control state. For $n\geq 0$, let $W_{n+1}$ consist of $W_n$ together with every configuration having an edge to a configuration in $W_n$.

The *rank* of a configuration $v$ is the least $n$ for which $v\in W_n$, or $\infty$ if there is no such $n$. Thus $W=\bigcup_{n\geq 0}W_n$ consists of exactly the configurations from which a final configuration is reachable, and on $W$ the rank is the length of a shortest directed path to one. A final configuration has rank zero: the path may be empty.

## Depends on

- [Configuration graph of a deterministic real-time pushdown automaton](real-time-pushdown-configuration-graph.md)

## Proof depends on

None.

## Sources

- A. Carayol and O. Serre, [“Marking shortest paths on pushdown graphs does not preserve MSO decidability”](https://doi.org/10.1016/j.ipl.2016.04.015), *Information Processing Letters* 116 (2016), 638–643; [arXiv:1510.04000v2](https://arxiv.org/abs/1510.04000v2), §2.1, pp. 4–5 (the sets $W_n$, reachability and rank).
