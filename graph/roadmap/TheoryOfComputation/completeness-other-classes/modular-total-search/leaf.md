# LEAF

The search relation in which a bitstring $y$ is a solution of an input bitstring $x$
as follows. Suppose that $x$ decodes, under the canonical bitstring encoding, to a pair $(d, C)$ of
a bitstring $d$, whose length is the dimension $n$, and a circuit $C$, a list of gates as in circuit
satisfiability. For a node $v$ of $\{0,1\}^n$, let $C(v)$ be its set of potential neighbours: the
nodes $u \ne v$ among the two consecutive blocks of $n$ entries, cut short where the list ends, of
the last $2 n$ gate values of $C$ on input $v$, or of all of them if $C$ has fewer than $2 n$ gates.
If $|C(0^n)| = 1$, then $y$ is a solution exactly when either $y$ is a node $v \ne 0^n$ with
$|C(v)| = 1$ (another leaf), or $y$ is the concatenation $u v$ of two nodes $u$ and $v$ with
$u \in C(v)$ and $v \notin C(u)$ (an inconsistent edge). If $|C(0^n)| \ne 1$, or $x$ does not
decode, its only solution is the empty bitstring.

## Sources

- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019), arXiv:1912.03729v2: §2, p. 5.
