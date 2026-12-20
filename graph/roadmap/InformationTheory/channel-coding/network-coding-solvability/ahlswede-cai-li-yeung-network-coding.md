# Ahlswede–Cai–Li–Yeung and Li–Yeung–Cai theorem: max-flow min-cut capacity for linear network coding

Allowing intermediate network nodes to compute linear combinations of incoming packets rather than merely routing copies achieves the exact information-theoretic multicast min-cut capacity of any directed acyclic network, and can strictly exceed pure routing capacity.

**Theorem (Ahlswede, Cai, Li, and Yeung, 2000; Li, Yeung, and Cai, 2003; Koetter and Médard, 2003; Jaggi et al., 2005).** Let $G = (V, E)$ be a finite directed acyclic multigraph with unit-capacity arcs, a single source $s \in V$, and a set of receivers $T = \{t_1, \dots, t_k\} \subseteq V \setminus \{s\}$. Let

$$
h = \min_{t \in T} \mathrm{mincut}_G(s, t)
$$

be the minimum $s$–$t$ directed edge-cut capacity across all receivers. Then:

1. (**Converse**) No network code (linear or nonlinear) can multicast information from $s$ simultaneously to all receivers $t \in T$ at rate exceeding $h$ symbols per network use.
2. (**Linear achievability**) Over any sufficiently large finite field $\mathbb{F}_q$ (specifically any $\mathbb{F}_q$ with $q \ge |T|$ by Jaggi et al., 2005, or $q > |T|$ via the algebraic construction of Koetter and Médard, 2003 and Ho et al., 2006), there exists a scalar linear network code over $\mathbb{F}_q$ that simultaneously multicasts $h$ independent $\mathbb{F}_q$-symbols from $s$ to every receiver $t \in T$.

## Depends on

- [Directed multigraph](../../../Biology/bioinformatics/walks-and-path-covers-in-assembly-graphs/omnitigs-and-safe-walks-in-genome-assembly/multigraph.md)

## Proof depends on

- [Max-flow min-cut theorem for arc networks](../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/arc-max-flow-min-cut.md)

## Expansion

Add planned definition pages for $s$–$t$ edge-cut capacity, single-source multicast network codes, and scalar linear network codes over $\mathbb{F}_q$ (assigning local encoding coefficients $m_{e', e} \in \mathbb{F}_q$ to adjacent arc pairs, yielding global transfer matrices $M_t \in \mathbb{F}_q^{h \times h}$ at each receiver $t \in T$). Prove: (1) the cut-set converse bound $R \le \min_{t \in T} \mathrm{mincut}_G(s, t)$; (2) the Koetter–Médard algebraic characterization: for each receiver $t \in T$, by the max-flow min-cut theorem on directed arc networks ([the directed max-flow min-cut theorem](../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/arc-max-flow-min-cut.md)) there exist $h$ arc-disjoint $s$–$t$ paths, certifying that $P_t(\mathbf{m}) = \det(M_t(\mathbf{m}))$ is not identically zero; and (3) apply the Schwartz–Zippel / Combinatorial Nullstellensatz lemma (Ho et al., 2006) or Jaggi et al.'s (2005) deterministic sequential edge-by-edge vector-space avoidance construction to find coefficients over $\mathbb{F}_q$ ($q \ge |T|$) making every $M_t$ simultaneously invertible.

## Sources

- R. Ahlswede, N. Cai, S.-Y. R. Li, and R. W. Yeung, "Network information flow", *IEEE Transactions on Information Theory* 46(4) (2000), 1204–1216.
- S.-Y. R. Li, R. W. Yeung, and N. Cai, "Linear network coding", *IEEE Transactions on Information Theory* 49(2) (2003), 371–381.
- R. Koetter and M. Médard, "An algebraic approach to network coding", *IEEE/ACM Transactions on Networking* 11(5) (2003), 782–795.
- S. Jaggi, P. Sanders, P. A. Chou, M. Effros, S. Egner, K. Jain, and L. M. G. M. Tolhuizen, "Polynomial time algorithms for multicast network code construction", *IEEE Transactions on Information Theory* 51(6) (2005), 1973–1982.
- T. Ho, M. Médard, R. Koetter, D. R. Karger, M. Effros, J. Shi, and B. Leong, "A random linear network coding approach to multicast", *IEEE Transactions on Information Theory* 52(10) (2006), 4413–4430.
