# Borodin–Cook: a time-space tradeoff for sorting

Borodin and Cook proved that sorting n integers from a polynomial range on a general sequential model, R-way branching programs, requires a time-space product of order n squared over log n.

**Theorem (Borodin–Cook, 1982).** An $R$-way branching program on inputs $x_1, \ldots, x_n \in \{1, \ldots, R\}$ is a directed acyclic graph with a start node in which every non-sink node queries one input $x_i$ and has $R$ outgoing edges labelled by its possible values; edges may carry output pairs $(j, v)$ meaning that the $j$-th output is $v$. It sorts if, for every input, the outputs along the computation path are exactly the sorted sequence of the inputs. Its time $T$ is its depth and its space $S$ is $\log_2$ of its number of nodes. Then every $R$-way branching program that sorts $n$ integers from $\{1, \ldots, n^2\}$ (so $R = n^2$) satisfies

$$
T \cdot S = \Omega\!\left(\frac{n^2}{\log n}\right).
$$

## Expansion

Write $N = n$. If $S \ge c N/\log N$ for a suitable constant $c$, the bound follows from $T \ge N$ (every input must be read on some input pair differing in one coordinate), so assume $S < cN/\log N$; also $S \ge \log_2 N$, since the program has at least $N$ nodes. Cut every computation path into consecutive slices of $\alpha N$ steps, for a small constant $\alpha > 0$. Starting from any fixed node, the next $\alpha N$ steps form an $R$-way decision tree of depth $\alpha N$; probes may repeat an input, and the program is not read-once. The main lemma of Borodin and Cook states that for an input chosen uniformly among the inputs with distinct values in $\{1, \ldots, N^2\}$, the probability that such a decision tree outputs more than $k$ correct pairs $(j, v)$ of the sorted sequence decays exponentially in $k$ for $k \ge C\, S \log N$, with enough decay to beat a union bound over the at most $2^S$ possible start nodes. Hence there is an input with distinct values on which every slice, whatever node it starts from, outputs at most $O(S \log N)$ correct sorted values. Since all $N$ outputs must be produced, at least $\Omega(N/(S \log N))$ slices are needed, each of length $\alpha N$, so $T = \Omega(N^2/(S \log N))$, that is, $TS = \Omega(N^2/\log N)$. Nodes are the program's vertices, every edge carries its query outcome and possibly output pairs, and the space measure counts all nodes.

Key unstated prerequisites needed before this node is ready for formalization:

- $R$-way branching programs as a general sequential model with time and space measures, with repeated probes allowed.
- The Borodin–Cook main lemma on the probability that a shallow decision tree outputs many correct sorted values on a random input with distinct values.
- The slicing argument with a union bound over start nodes, and the trivial case of large $S$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Borodin and S. A. Cook, "A time-space tradeoff for sorting on a general sequential model of computation", SIAM Journal on Computing 11(2) (1982), 287–297, [doi:10.1137/0211022](https://doi.org/10.1137/0211022) (the main theorem $TS = \Omega(N^2/\log N)$ for $R = N^2$, and its main lemma on $\alpha N$-depth $R$-way trees, proved in the body of the paper).
