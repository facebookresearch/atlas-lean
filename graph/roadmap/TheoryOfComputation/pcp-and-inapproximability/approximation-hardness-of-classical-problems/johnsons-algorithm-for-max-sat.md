# Johnson's algorithm approximates MAX-SAT within 1 − 2^{−k}

Instances are bitstrings encoding a unary variable count $u$ and a CNF $\varphi$, a list of clauses of signed literals. The algorithm decodes the instance and runs Johnson's sweep on $\varphi$: it fixes the variables in increasing order by comparing exact conditional expectations of the number of satisfied clauses, choosing true on ties; literals are deduplicated within each clause, out-of-range literals are discarded, and duplicate clauses are counted separately. It outputs the assignment bits in variable order, or the empty list if decoding fails.

The algorithm runs on a multi-tape Turing machine in time $c(n + 1)^d$ for some $c$ and $d$, where $n$ is the input length, and its set of encoded input–output pairs is in $\mathsf{P}$.

For every encoded instance whose variable indices are all below $|u|$:

- the output is Johnson's assignment, of length $|u|$ and at most the input length;
- if every clause has at least $k$ distinct signed literals, the output satisfies at least $(1 - 2^{-k})$ times the number of clauses, and at least $(1 - 2^{-k})$ times the number of clauses satisfied by any assignment;
- if every clause has at most three literals, then for every assignment $a$ no longer than the input, the MAX-3SAT objective of $a$ equals the number of clauses satisfied when variable $i$ takes the value $a_i$, read as false when $i$ is at least the length of $a$;
- if every clause has exactly three distinct literals, the MAX-3SAT value of the output is at least $7/8$ times the number of clauses, and at least $7/8$ times the value of any assignment no longer than the input.

## Expansion

Statement prerequisites:

- [The MAX-3SAT objective](../approximability-of-max-3sat/max3-satval.md)
- [Polynomial time on multi-tape machines](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/p.md)

## Sources

- D. S. Johnson, "Approximation Algorithms for Combinatorial Problems", Journal of Computer and System Sciences 9(3), 1974.
- D. P. Williamson and D. B. Shmoys, "The Design of Approximation Algorithms", Cambridge University Press, 2011.
