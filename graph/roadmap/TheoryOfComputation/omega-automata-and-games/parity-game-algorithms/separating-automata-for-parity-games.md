# Separating automata for parity games

Let $n,d$ be nonnegative integers, and let $A$ be an acceptor of infinite words over
$\{1,\ldots,d\}$. A parity graph on $n$ vertices is a directed graph with an edge relation
labelled by letters of this alphabet. Labelled edges are not required to exist out of every
vertex. An infinite path starting at $v$ reads the label of each successive edge. A word
satisfies even parity if the largest priority occurring infinitely often is even. A graph
satisfies even parity from $v$ if all infinite paths from $v$ read such words. This holds
vacuously when there is no infinite path from $v$.

The acceptor $A$ is **$(n,d)$-separating** if both conditions hold:

- For every graph on exactly $n$ vertices and every start $v$ from which the graph satisfies
  even parity, $A$ accepts every infinite word read along a path from $v$ in that graph.
- Every infinite word accepted by $A$ satisfies even parity, whether or not it comes from
  a graph on $n$ vertices.

The predicate imposes no finiteness, determinism, or safety condition on the acceptor.
If $n=0$, the first condition has no start vertex to test. If $d=0$, there are no infinite
words over the alphabet, so neither condition imposes a restriction.

## Related topics

- [Parity winning condition of a player](../parity-games/wins.md)
- [Characterization by reachable nonempty closed walks](satisfies-parity-from-iff-all-reachable.md)
- [Safety automata and their acceptance rule](accepts-iff.md)

## Sources

- J. Fearnley and N. Fijalkow, “Parity games”, in N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026, [§2.4, Definition 2.1](https://arxiv.org/abs/2305.10546v2) (version 2 numbering), for the two separator clauses. The definition here is a predicate on any infinite-word acceptor.
- W. Czerwiński, L. Daviaud, N. Fijalkow, M. Jurdziński, R. Lazić and P. Parys, [Universal trees grow inside separating automata: quasi-polynomial lower bounds for parity games](https://arxiv.org/abs/1807.10546v2), SODA 2019, §3.3, for the distinction between excluding all odd-parity words and only those in the odd-cycle language.
