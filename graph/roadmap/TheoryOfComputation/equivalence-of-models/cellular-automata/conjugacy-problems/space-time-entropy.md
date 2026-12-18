# Space–time formula for cellular automaton entropy

Let $F$ be a cellular automaton on the full shift $A^{\mathbb M^d}$ over a finite alphabet, with $\mathbb M=\mathbb N$ or $\mathbb Z$. Put $C_n=\{0,\ldots,n-1\}^d$. Write $\mathcal R_F(n,t)$ for the set of distinct $C_n\times\{0,\ldots,t-1\}$ patterns occurring in the space–time diagrams of $F$: the successive configurations of such a diagram satisfy $c^{(i+1)}=F(c^{(i)})$. The topological entropy of the time evolution $F$, in bits, is

$$
h(F)=\lim_{n\to\infty}\lim_{t\to\infty}\frac{1}{t}\log_2|\mathcal R_F(n,t)|.
$$

## Depends on

- [Configurations and translation shifts](../group-foundations/group-configurations.md)
- [Finite patterns and cylinders](../group-foundations/finite-patterns-and-cylinders.md)
- [Topological entropy of a self-map of a compact space](../../../../Dynamics/topological-symbolic-dynamics/topological-entropy/topological-entropy.md)
- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)
- [Local rules on the one-sided full shift](one-sided-local-rules.md)

## Proof depends on

None.

## Sources

- J. Jalonen and J. Kari, “On the conjugacy problem of cellular automata,” *Information and Computation* 274 (2020), 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531). Numbering in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1): §2.2, space–time diagrams and the definition of topological entropy.
