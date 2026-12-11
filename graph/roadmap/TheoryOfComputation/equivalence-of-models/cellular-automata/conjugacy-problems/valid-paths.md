# Valid paths in a lattice orientation

An orientation of $A^{\mathbb Z^2}$, for a finite alphabet $A$, is a pair $(\mathcal A,\delta)$. Here $\mathcal A\subseteq A^{C_n}$ is a set of allowed patterns on $C_n=\{0,\ldots,n-1\}^2$, and $\delta:A\to\{(1,0),(-1,0),(0,1),(0,-1)\}$ assigns a direction to each symbol. In a configuration $c$ put $s_c(p)=p+\delta(c_p)$.

A path $p_1,\ldots,p_k$ follows these arrows: $p_{i+1}=s_c(p_i)$ for $1\le i<k$. It is *valid* if at **each** $p_i$ the translated pattern $(\sigma_{p_i}c)|_{C_n}$ belongs to $\mathcal A$, and for every $x\in\mathbb Z^2$, $s_c(x)=s_c(p_i)$ implies $x=p_i$. An orientation is *acyclic* if no valid path in any configuration contains a cycle.

For such an orientation, $I(c)$ denotes the maximal number of pairwise disjoint infinite valid paths in $c$, and $I(\mathcal A,\delta)$ is the supremum of $I(c)$ over all configurations.

## Depends on

- [Configurations and translation shifts](../group-foundations/group-configurations.md)
- [Finite patterns and cylinders](../group-foundations/finite-patterns-and-cylinders.md)

## Proof depends on

None.

## Sources

- J. Jalonen and J. Kari, “On the conjugacy problem of cellular automata,” *Information and Computation* 274 (2020), 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531). Numbering in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1): §5.1, definitions before Propositions 9 and 10.
