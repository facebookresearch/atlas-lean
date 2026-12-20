# LEAF_q

For $q \in \mathbb{N}$ (LEAF$_q$ is considered for $q \ge 2$), the search relation
in which a bitstring $y$ is a solution of an input bitstring $x$ as follows. If $x$ decodes, under
the canonical bitstring encoding, to an instance $(s, C)$, with dimension $n = |s|$ and designated
vertex $v^* = s$, then $y$ is a solution exactly when $y$ is a node $v$ of $\{0,1\}^n$ such that
either $v = v^*$ and $\deg v^* \equiv 0 \pmod q$, or $v \ne v^*$ and $\deg v \not\equiv 0 \pmod q$,
where $\deg v$ is the number of hyperedges that contain $v$. If $x$ does not decode, its only
solution is the empty bitstring.

Here the hyperedges are the sets $e$ of exactly $q$ nodes of $\{0,1\}^n$ such that $e$ is one of the
$q$ sets that $C$ lists at each node of $e$, where the $i$-th of these sets, for $i < q$, is
$\{b_{i q}, \dots, b_{i q + q - 1}\}$ for the consecutive blocks $b_0, \dots, b_{q^2 - 1}$ of $n$
entries, cut short where the list ends, of the last $q^2 n$ gate values of $C$ on input that node,
or of all of them if $C$ has fewer than $q^2 n$ gates.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: Definition 2.3, which writes the condition for the trivial solution with $\deg(v)$; it is read here as $\deg(v^*)$.
