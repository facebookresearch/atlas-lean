# Separating automata for parity games

A *parity graph* is a directed graph whose edges carry priorities in $\{1, \dots, d\}$; no vertex is required to have a successor. It *satisfies parity* from a vertex $v$
if the sequence of priorities read along every infinite path from $v$ satisfies the [parity condition](../parity-games/wins.md), that is, the largest priority occurring infinitely often is
even; this holds vacuously when no infinite path starts at $v$. An automaton $A$ reading infinite words
over $\{1, \dots, d\}$, with any notion of acceptance, is *$(n, d)$-separating* if

- for every parity graph $G$ on the $n$ vertices $\{1, \dots, n\}$ with priorities in $\{1, \dots, d\}$ and every vertex $v$ from which $G$ satisfies
  parity, $A$ accepts the sequence of priorities of every infinite path from $v$, and
- every word accepted by $A$ satisfies the parity condition.

## Remarks

In a finite parity graph, satisfying parity from $v$ is equivalent to every nonempty closed walk reachable from $v$ having an even largest priority ([Satisfies Parity From iff all Reachable Closed Walks Even](satisfies-parity-from-iff-all-reachable.md)). A *safety automaton* is a finite automaton on infinite words with a set of rejecting states, which accepts a word when some infinite run never visits a rejecting state, its initial state included ([Accepts iff](accepts-iff.md)).

## Sources

- N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026, doi:10.1017/9781009500678 (numbering of the version arXiv:2305.10546v2, 2025), Chapter 2 (J. Fearnley and N. Fijalkow, "Parity games"): Section 2.4, Definition 2.1 and the preceding definitions of parity graphs and of safety automata.
- W. Czerwiński, L. Daviaud, N. Fijalkow, M. Jurdziński, R. Lazić and P. Parys, "Universal trees grow inside separating automata: quasi-polynomial lower bounds for parity games", *Proceedings of the 30th ACM-SIAM SODA*, 2019, arXiv:1807.10546v2: Sections 3.2 and 3.3 (safety automata and separators).
