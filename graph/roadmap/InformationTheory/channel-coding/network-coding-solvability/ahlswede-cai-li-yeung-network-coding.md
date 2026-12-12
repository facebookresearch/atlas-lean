# Ahlswede–Cai–Li–Yeung and Li–Yeung–Cai theorem: max-flow min-cut capacity for linear network coding

Allowing intermediate network nodes to compute linear combinations of incoming packets rather than merely routing copies achieves the exact information-theoretic multicast min-cut capacity of any directed acyclic network, strictly surpassing routing capacity.

**Theorem (Ahlswede, Cai, Li, and Yeung, 2000; Li, Yeung, and Cai, 2003; Koetter and Médard, 2003).** Let $G = (V, E)$ be a finite directed acyclic multigraph with unit-capacity edges, a single source $s \in V$, and a set of receivers $T = \{t_1, \dots, t_k\} \subseteq V \setminus \{s\}$. Let

$$
h = \min_{t \in T} \mathrm{mincut}_G(s, t)
$$

be the minimum $s$–$t$ edge-cut capacity across all receivers. Then:

1. (**Converse**) No network code (linear or nonlinear) can multicast information from $s$ simultaneously to all receivers $t \in T$ at rate exceeding $h$ symbols per network use.
2. (**Linear achievability**) Over any sufficiently large finite field $\mathbb{F}_q$ (specifically $q > |T|$), there exists a scalar linear network code over $\mathbb{F}_q$ that simultaneously multicasts $h$ independent $\mathbb{F}_q$-symbols from $s$ to every receiver $t \in T$.

On the butterfly network, $h = 2$ is achieved by linear XOR network coding whereas pure packet routing achieves rate at most $3/2$.

## Depends on

- [Max-flow min-cut theorem for arc networks](../../../GraphTheory/matchings-and-flows/flows-on-arc-networks/arc-max-flow-min-cut.md)
- [Edge-disjoint paths](../../../GraphTheory/paths-cycles-connectivity/menger-s-theorem/is-edge-disjoint-stpaths.md)

## Proof depends on

- [Max-flow min-cut theorem for arc networks](../../../GraphTheory/matchings-and-flows/flows-on-arc-networks/arc-max-flow-min-cut.md)
- [Edge-disjoint paths](../../../GraphTheory/paths-cycles-connectivity/menger-s-theorem/is-edge-disjoint-stpaths.md)

## Expansion

Formalize single-source multicast network codes and scalar linear network codes over $\mathbb{F}_q$ (assigning local encoding coefficients $m_{e', e} \in \mathbb{F}_q$ to adjacent edge pairs, yielding global transfer matrices $M_t \in \mathbb{F}_q^{h \times h}$ at each receiver $t \in T$). Prove: (1) the cut-set converse bound $R \le \min_{t \in T} \mathrm{mincut}_G(s, t)$; (2) the Koetter–Médard algebraic characterization: for each receiver $t \in T$, by Menger's / max-flow min-cut theorem there exist $h$ edge-disjoint $s$–$t$ paths, which certify that the polynomial $P_t(\mathbf{m}) = \det(M_t(\mathbf{m}))$ is not identically zero (setting $m_{e', e} = 1$ along those $h$ paths gives $M_t = I_h$); and (3) apply the Schwartz–Zippel / Combinatorial Nullstellensatz lemma (or the Li–Yeung–Cai sequential edge-by-edge vector-space avoidance construction) to prove that over $\mathbb{F}_q$ with $q > |T|$ there exists an assignment making every $M_t$ simultaneously invertible.

## Sources

- R. Ahlswede, N. Cai, S.-Y. R. Li, and R. W. Yeung, "Network information flow", *IEEE Transactions on Information Theory* 46(4) (2000), 1204–1216.
- S.-Y. R. Li, R. W. Yeung, and N. Cai, "Linear network coding", *IEEE Transactions on Information Theory* 49(2) (2003), 371–381.
- R. Koetter and M. Médard, "An algebraic approach to network coding", *IEEE/ACM Transactions on Networking* 11(5) (2003), 782–795.
