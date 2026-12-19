# Potential neighbours in a LEAF instance

For a circuit $C$ and a node $v$ of $\{0,1\}^n$,
the set $C(v)$ of the potential neighbours of $v$: the nodes $u \ne v$ among the two consecutive
blocks of $n$ entries, cut short where the list ends, of the last $2 n$ gate values of $C$ on input
$v$, or of all of them if $C$ has fewer than $2 n$ gates.

## Sources

- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019), arXiv:1912.03729v2: §2, p. 5, where the circuit gives each node a set of at most two potential neighbours, never the node itself; the source encodes these sets otherwise (§2, p. 4).
