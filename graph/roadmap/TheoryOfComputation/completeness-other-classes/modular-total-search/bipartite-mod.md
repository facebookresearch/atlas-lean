# BIPARTITE_q

For $q \in \mathbb{N}$ (BIPARTITE$_q$ is considered for $q \ge 2$), the search
relation in which a bitstring $y$ is a solution of an input bitstring $x$ as follows. Suppose that
$x$ decodes, under the canonical bitstring encoding, to an instance $(s, k, C)$, with dimension
$n = |s|$ and designated node $v^* = s$, which may lie on either side of the graph $G$ of the
instance. Then $y$ is a solution exactly when $y$ is a node $v$ of $\{0,1\}^n$ such that either
$v = v^*$ and $\deg_G v^* \equiv 0 \pmod q$ (the trivial solution), or $v \ne v^*$ and
$\deg_G v \not\equiv 0 \pmod q$. If $x$ does not decode, its only solution is the empty bitstring.

Here $G$ is the simple graph on $\{0,1\}^n$ with the sides $V$, the nodes whose first bit is $0$
(for $n = 0$, the only node), and $U$, the nodes whose first bit is $1$, and with an edge between
$v \in V$ and $u \in U$ when each of them is among the $k$ nodes that $C$ lists at the other. The
nodes that $C$ lists at a node $v$ are the $k$ consecutive blocks of $n$ entries, cut short where
the list ends, of the last $k n$ gate values of $C$ on input $v$, or of all of them if $C$ has fewer
than $k n$ gates.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §1, p. 1, where the designated node may lie on either side, as here, and Definition 2.1, which puts it on the side $V$.
