# LONELY_q

For $q \in \mathbb{N}$ (LONELY$_q$ is considered for $q \ge 2$), the search
relation in which a bitstring $y$ is a solution of an input bitstring $x$ as follows. Suppose that
$x$ decodes, under the canonical bitstring encoding, to a valid instance $(d, C, S)$: its dimension
$n = |d|$ is at least $1$, every entry of $S$ is the bitstring of a vertex of $[q]^n$, and the set
$V^*$ of these vertices, the designated ones, has $1 \le |V^*| \le q - 1$ elements. Then $y$ is a
solution exactly when $y$ is the bitstring of a vertex $v$ of $[q]^n$ such that either $v \in V^*$
and $\deg v = 1$, or $v \notin V^*$ and $\deg v = 0$, where $\deg v$ is the number of hyperedges of
the instance that contain $v$. If $x$ does not decode, or decodes to an instance that is not valid,
its only solution is the empty bitstring.

Here the bitstring of a vertex of $[q]^n = \{0, \dots, q - 1\}^n$ concatenates the $b$-bit binary
expansions of its coordinates, least significant bit first, where $b = \lceil \log_2 q \rceil$
($b = 0$ if $q = 0$); and the hyperedges are the sets $\{w_0, \dots, w_{q-1}\}$ of $q$ pairwise
distinct vertices with $C(w_i) = w_{i+1}$ for $i < q - 1$ and $C(w_{q-1}) = w_0$, where the circuit
$C$ is read as a partial map on $[q]^n$: $C(v) = u$ when the last $n b$ gate values of $C$ on input
the bitstring of $v$ (all of them if $C$ has fewer than $n b$ gates) form the bitstring of $u$.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: Definition 2.2, which asks only $|V^*| \le q - 1$; the conditions $n \ge 1$ and $|V^*| \ge 1$ on valid instances are added here.
