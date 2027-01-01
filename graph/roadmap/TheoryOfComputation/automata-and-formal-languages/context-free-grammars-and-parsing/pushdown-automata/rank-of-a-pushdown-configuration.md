# Rank of a pushdown configuration

In the [configuration graph](pushdown-configuration-graphs.md) $G_{\mathcal P}$ of a deterministic
real-time pushdown automaton, the *rank* $r(v)$ of a vertex $v$ is the minimum length of a
[finite run](../../../../ComputerScience/process-calculi/labelled-transition-systems/finite-run.md)
from $v$ to any final configuration, counting one step per edge regardless of the label.
If no final configuration is reachable from $v$, set $r(v)=\infty$.

In terms of the successive sets of vertices in the backwards search, start with the set $W_0$ of
final configurations. For $n\ge 0$ put

$$
W_{n+1}=W_n\cup\{v:\exists a\,\exists w\in W_n,\ v\xrightarrow{a}w\},
\qquad W=\bigcup_{n\ge 0}W_n,
$$

where $a$ ranges over the input alphabet. For $v\in W$ the rank is the first index $n$ with
$v\in W_n$. In particular a final configuration has rank zero, with no edge needed.

## Depends on

- [Configuration graphs of deterministic real-time pushdown automata](pushdown-configuration-graphs.md)
- [Finite run](../../../../ComputerScience/process-calculi/labelled-transition-systems/finite-run.md)

## Proof depends on

None.

## Sources

- A. Carayol and O. Serre, [*Marking Shortest Paths On Pushdown Graphs Does Not Preserve MSO Decidability*](https://arxiv.org/pdf/1510.04000v2), *Information Processing Letters* 116(10), 638–643 (2016), arXiv:1510.04000v2, abstract, §2, p. 3 (reachability), and §2.1, pp. 4–5 (the sets $W_n$, their union and rank).
