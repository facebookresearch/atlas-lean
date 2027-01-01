# Spielman–Teng local graph clustering theorem (Nibble algorithm)

A low-conductance cluster near a given seed vertex can be discovered in time proportional to the target cluster volume times $\mathrm{polylog}(m) / \varphi^4$, via truncated random walks (Nibble).

**Theorem (Spielman and Teng, 2004/2013, Theorem 2.1).** Let $G = (V, E)$ be an undirected graph with $m = |E| \ge 2$ edges. For $S \subseteq V$, let $\mathrm{vol}(S) = \sum_{v \in S} \deg_G(v)$ be its volume (so $\mathrm{vol}(V) = 2m$). If $S$ and $V \setminus S$ both have positive volume, let $\Phi(S) = |E(S, V \setminus S)| / \min(\mathrm{vol}(S), \mathrm{vol}(V \setminus S))$ be the conductance of $S$. There exists a universal constant $c_1 > 0$ such that for every target conductance $\varphi \in (0, 1)$, every starting vertex $v \in V$ of positive degree, and every integer scale $b \in \{0, 1, \dots, \lceil \log_2 m \rceil\}$, the algorithm $\mathrm{Nibble}(G, v, \varphi, b)$ runs in time $O\!\left(2^b \log^6 m / \varphi^4\right)$ and satisfies properties (N.1)–(N.3):

1. (**Conductance and volume bound, (N.1)**) Whenever $S = \mathrm{Nibble}(G, v, \varphi, b)$ is nonempty, $0 < \mathrm{vol}(S) \le \frac{5}{6}\mathrm{vol}(V)$ and $\Phi(S) \le \varphi$;
2. (**Diffusion core and cluster overlap, (N.2)**) Every vertex subset $C \subseteq V$ satisfying $0 < \mathrm{vol}(C) \le \frac{2}{3}\mathrm{vol}(V)$ and $\Phi(C) \le c_1 \varphi^2 / \log^3 m$ (that is, $\varphi \ge \sqrt{\Phi(C) \log^3 m / c_1}$) contains a subset of good starting vertices $C^g \subseteq C$ with $\mathrm{vol}(C^g) \ge \frac{1}{2}\mathrm{vol}(C)$ such that if $v \in C^g$ and $S = \mathrm{Nibble}(G, v, \varphi, b)$ is nonempty, then $\mathrm{vol}(S \cap C) \ge 2^{b - 1}$;
3. (**Existence of a good scale, (N.3)**) The subset $C^g$ partitions into sets $C_0^g, C_1^g, \dots, C_{\lceil \log_2 m \rceil}^g$, some of which can be empty, such that for every $b \in \{0, 1, \dots, \lceil \log_2 m \rceil\}$ and every $v \in C_b^g$, $\mathrm{Nibble}(G, v, \varphi, b)$ returns a nonempty set $S$. (The source introduces $\mathrm{Nibble}$ for positive $b$, but the partition in its proof has the class $b = 0$ too, for starting vertices whose walk keeps a certain share of its probability mass on a volume below $2$.)

## Depends on

- [Cut conductance, phi-expanders and degree-preserving induced subgraphs](../../../graph-families-and-operations/expansion-and-mixing/expander-decomposition-and-pruning/conductance-and-phi-expanders.md)
- [Volume of a vertex set](volume.md)

## Proof depends on

- [Cheeger's inequality, hard direction](exists-threshold-cut-le-sqrt.md)

## Expansion

Formalize lazy random walks $p_t = W^t \chi_v$ and the Lovász–Simonovits mixing curve $I(p, x)$, the maximum of $\sum_{u \in V} w_u\, p(u)$ over fractional vertex weights $w \in [0, 1]^V$ of total volume $\sum_{u \in V} w_u \deg_G(u) = x$. Weights in $\{0, 1\}$ alone would leave gaps: a triangle has no set of volume $1$. Prove: (1) the Lovász–Simonovits curve-evolution inequality showing that if at every step $1 \le j \le t$ every sweep cut of $p_j$ with positive volume on both sides has conductance $> \varphi$, then the excess $I(p_t, x) - x/(2m)$ of the curve over its equilibrium, the line $x/(2m)$, decays exponentially at rate $(1 - \varphi^2 / 8)^t$ (the curve itself does not tend to $0$); (2) truncating small entries below threshold $\varepsilon(b, \varphi, m)$ bounds the support size of each truncated distribution vector $q_t$ by $O(2^b \log^3 m / \varphi^2)$ while perturbing $L_1$ mass by at most $t \varepsilon \cdot \mathrm{vol}$; and (3) for $v \in C_b^g$, the truncated walk at this scale $b$ yields a sweep cut ([Cheeger's inequality, hard direction](exists-threshold-cut-le-sqrt.md)) with conductance at most $\varphi$ and overlap $\mathrm{vol}(S \cap C) \ge 2^{b-1}$ within total work $O(2^b \log^6 m / \varphi^4)$, because the full walk $p_t$ retains substantial probability mass inside $C$ at every step up to the limit of $\Theta(\varphi^{-2} \log^2 m)$ steps in the algorithm, and at this scale the truncated walk $q_t$ stays close enough to it. At another scale the output can be empty, and the overlap is claimed only for a nonempty output, as in (N.2): if $G$ consists of eight disjoint edges and $C$ of the two ends of one of them, then $\mathrm{vol}(C) = 2$, and at $b = 3$ no set overlaps $C$ in volume $4$.

## Sources

- D. A. Spielman and S.-H. Teng, "A local clustering algorithm for massive graphs and its application to nearly linear time graph partitioning", *SIAM Journal on Computing* 42(1) (2013), 1–26, Section 2.1.5 (Theorem 2.1).
- D. A. Spielman and S.-H. Teng, "Nearly-linear time algorithms for graph partitioning, graph sparsification, and solving linear systems", *Proceedings of the 36th Annual ACM Symposium on Theory of Computing (STOC 2004)*, 81–90.
