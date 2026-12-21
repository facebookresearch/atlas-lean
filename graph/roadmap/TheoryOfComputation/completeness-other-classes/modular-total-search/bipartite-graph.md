# The graph of a BIPARTITE_q instance

For a circuit $C$ and $k, n \in \mathbb{N}$, the simple
graph $G = (V \cup U, E)$ on $\{0,1\}^n$, where $U$ is the set of the nodes whose first bit is $1$,
$V$ is the set of the other nodes (for $n = 0$, the only node), and $\{v, u\} \in E$ exactly when
$v \in V$, $u \in U$, $v$ is among the nodes listed by $C$ at $u$, and $u$ is among the nodes listed
by $C$ at $v$. Here the nodes listed by $C$ at a node $v$ are the $k$ consecutive blocks of $n$
entries, cut short where the list ends, of the last $k n$ gate values of $C$ on input $v$, or of all
of them if $C$ has fewer than $k n$ gates.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: Definition 2.1 (the two sides, told apart by the first bit, and the edges between nodes that list each other).
