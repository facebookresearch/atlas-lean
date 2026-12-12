# Jaggi et al. polynomial-time construction of multicast network codes

For any feasible multicast problem, a linear network code achieving the min-cut rate to every receiver can be constructed deterministically in polynomial time over any finite field with at least as many elements as receivers.

**Theorem (Jaggi et al., 2005).** Let $G = (V, E)$ be a finite directed acyclic graph with unit-capacity edges, a source $s$, and receivers $t_1, \ldots, t_d$ ($d \ge 1$) such that the min-cut from $s$ to each $t_j$ is at least $h \ge 1$. For every finite field $\mathbb{F}_q$ with $q \ge d$, there is a deterministic algorithm, using a number of field operations polynomial in $|E|$, $d$ and $h$ (the paper's bound is $O(|E|\, d\, h(h + d))$), that outputs a linear network code over $\mathbb{F}_q$ delivering all $h$ source symbols to every receiver.

## Expansion

Fix, for each receiver $t_j$, $h$ edge-disjoint paths from $s$ to $t_j$. Process the edges in topological order and maintain, for each receiver, the $h$ current frontier edges of its paths, whose global coding vectors must stay linearly independent. When an edge $e$ is processed, its global coding vector must be chosen in the span $W$ of the global vectors of the edges entering its tail. For each receiver $j$ whose paths use $e$, replacing the old frontier edge by $e$ keeps independence exactly when the new vector avoids the span $U_j$ of the other $h - 1$ frontier vectors of $j$, and $U_j \cap W$ is a proper subspace of $W$ because the old frontier vector lies in $W \setminus U_j$. A vector space over $\mathbb{F}_q$ is not the union of $d \le q$ proper subspaces, so a valid choice exists for $q \ge d$; the paper finds one deterministically within the stated operation count.

Key unstated prerequisites needed before this node is ready for formalization:

- Global coding vectors of a linear network code.
- Edge-disjoint path decompositions from max-flow.
- A vector space over $\mathbb{F}_q$ is not a union of at most $q$ proper subspaces, and the deterministic selection procedure.

## Depends on

- [Koetter–Médard algebraic network coding](koetter-medard-algebraic-network-coding.md)

## Proof depends on

- [Koetter–Médard algebraic network coding](koetter-medard-algebraic-network-coding.md)
- [Linear code](../../error-correcting-codes/linear-codes/linear-code.md)

## Sources

- S. Jaggi, P. Sanders, P. A. Chou, M. Effros, S. Egner, K. Jain and L. M. G. M. Tolhuizen, "Polynomial time algorithms for multicast network code construction", *IEEE Transactions on Information Theory* 51(6) (2005), 1973–1982, [doi:10.1109/TIT.2005.847712](https://doi.org/10.1109/TIT.2005.847712) (the deterministic construction algorithm, its field-size requirement and its running time).
