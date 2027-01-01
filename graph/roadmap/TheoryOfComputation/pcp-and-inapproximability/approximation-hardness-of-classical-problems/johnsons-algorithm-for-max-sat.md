# Johnson's algorithm approximates MAX-SAT within 1 − 2^{−k}

Instances are bitstrings encoding a unary variable count $u$ and a CNF $\varphi$, a list of clauses of signed literals. The algorithm decodes the instance and runs Johnson's sweep on $\varphi$: it fixes the variables in increasing order by comparing exact conditional expectations of the number of satisfied clauses, choosing true on ties; literals are deduplicated within each clause, out-of-range literals are discarded, and duplicate clauses are counted separately. It outputs the assignment bits in variable order, or the empty list if decoding fails.

The algorithm runs on a multi-tape Turing machine in time $c(n + 1)^d$ for some $c$ and $d$, where $n$ is the input length, and its set of encoded input–output pairs is in $\mathsf{P}$.

The MAX-3SAT objective of an instance $w$ at an assignment $a$ (both bitstrings) is defined as follows. If $w$ decodes to a pair $(u, \varphi)$, $|a| \le |w|$, every literal of $\varphi$ has variable index below $|u|$ and every clause of $\varphi$ has at most three literals, it is the number of clauses of $\varphi$, counted with multiplicity, that contain a literal $(v, b)$ with $a_v = b$, where $a_v$ is the bit of $a$ at position $v$ (counting from $0$), read as false when $v \ge |a|$; in every other case it is $0$.

For every encoded instance whose variable indices are all below $|u|$:

- the output is Johnson's assignment, of length $|u|$ and at most the input length;
- if every clause has at least $k$ distinct signed literals, the output satisfies at least $(1 - 2^{-k})$ times the number of clauses, and at least $(1 - 2^{-k})$ times the number of clauses satisfied by any assignment;
- if every clause has at most three literals, then for every assignment $a$ no longer than the input, the MAX-3SAT objective at $a$ equals the number of clauses satisfied when variable $i$ takes the value $a_i$, read as false when $i$ is at least the length of $a$;
- if every clause is a list of length three whose entries are pairwise distinct, the MAX-3SAT objective at the output is at least $7/8$ times the number of clauses, and at least $7/8$ times the MAX-3SAT objective at any assignment no longer than the input.

## Sources

- D. S. Johnson, "Approximation Algorithms for Combinatorial Problems", Journal of Computer and System Sciences 9(3), 1974.
- D. P. Williamson and D. B. Shmoys, "The Design of Approximation Algorithms", Cambridge University Press, 2011.
