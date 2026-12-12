# Roughgarden: detecting Braess's paradox is hard, and building the whole network is an optimal approximation

Given a single-commodity network with latency functions and a traffic rate, choosing the subnetwork whose Wardrop equilibrium has the least common latency is NP-hard to approximate within 4/3 − ε for affine latencies and within ⌊n/2⌋ − ε in general, and keeping the whole network meets both thresholds.

**Theorem (Roughgarden, 2006).** An instance $(G, r, \ell)$ consists of a directed multigraph $G$ with $n$ vertices, a source $s$ and a sink $t$, a rational traffic rate $r > 0$, and for each edge $e$ a latency function $\ell_e$ that is nonnegative, continuous and nondecreasing; for the computational problems below, latency functions are given explicitly, affine ones by rational coefficients and general ones as continuous piecewise-linear functions by the rational coordinates of their breakpoints (constant after the last one). For a subgraph $H$ containing an $s$–$t$ path, let $L(H, r, \ell)$ be the common latency of the flow paths of a Wardrop equilibrium of rate $r$ in $H$; it is the same for every equilibrium. *Network design* asks for a subgraph $H$ minimizing $L(H, r, \ell)$, and an algorithm is a $c$-approximation if it runs in polynomial time and returns $H$ with $L(H) \le c \cdot \min_{H'} L(H')$. The *trivial algorithm* returns $H = G$.

1. Affine latencies $\ell_e(x) = a_e x + b_e$ with rational $a_e, b_e \ge 0$: the trivial algorithm is a $\frac43$-approximation, and for every $\varepsilon > 0$ there is no $(\frac43 - \varepsilon)$-approximation unless $\mathrm P = \mathrm{NP}$. Moreover, given an affine instance with $L(G) \gt 0$ that is either *paradox-free* ($L(H) \ge L(G)$ for every subgraph $H$) or *paradox-ridden* ($L(H) = \frac34 L(G)$ for some $H$), it is NP-complete to decide which; the requirement $L(G) \gt 0$ makes the two promises disjoint (with all latencies zero, both would hold).
2. General latencies: for every instance, $L(G, r, \ell) \le \lfloor n/2 \rfloor \cdot L(H, r, \ell)$ for every subgraph $H$ containing an $s$–$t$ path, and this factor is attained for every $n \ge 2$. For every $\varepsilon > 0$ there is no $(\lfloor n/2 \rfloor - \varepsilon)$-approximation unless $\mathrm P = \mathrm{NP}$, already for multigraphs with a fixed number $n \ge 4$ of vertices and for latency functions given in the explicit piecewise-linear form above, as in the source's construction; for such instances with $n \ge 4$, so that $\lfloor n/2 \rfloor \ge 2$, and with $L(G) \gt 0$, deciding between paradox-free instances and paradox-ridden ones ($L(H) = L(G)/\lfloor n/2 \rfloor$ for some $H$) is NP-hard. For $n \le 3$ the factor $\lfloor n/2 \rfloor$ is $1$ and the two promises would coincide. On simple graphs there is no $O(n^{1-\varepsilon})$-approximation for any constant $\varepsilon > 0$ unless $\mathrm P = \mathrm{NP}$.

The ratio $\lfloor n/2 \rfloor$ compares two equilibria, of $G$ and of a subnetwork $H$; it is not a bound on the price of anarchy, which is unbounded for general latencies even on two parallel links.

## Expansion

For the affine upper bound, let $f$ and $f^*$ be equilibria of $G$ and $H$. Then $C(f) = r L(G)$ and $C(f^*) = r L(H)$, and $f^*$ is a feasible flow in $G$, so the bound $C(f) \le \frac43 C(f^*)$ for affine latencies gives $L(G) \le \frac43 L(H)$. The general upper bound takes an acyclic equilibrium $f$ of $G$ and orders the vertices by their equilibrium distance $d(v)$ from $s$. Call an edge *light* if $f^*_e > 0$ and $f_e \le f^*_e$; every cut formed by an initial segment of the order contains a light edge, a light edge has latency at most $L(H)$, and an induction along the order shows $d(v_{2i}) \le i \cdot L(H)$, which gives $L(G) = d(t) \le \lfloor n/2 \rfloor L(H)$. The matching examples are the Braess graphs $B^k$ on $2k + 2$ vertices, where removing the $k$ zero-latency edges lowers the common latency from $k + 1$ to $1$.

The affine hardness is a reduction from two vertex-disjoint directed paths: the four terminals are joined to a new source and sink by edges of latency $x$ and $1$, all other edges have latency $0$, and at rate $1$ some subgraph has common latency $\frac32$ when the disjoint paths exist, while every subgraph has latency at least $2$ otherwise. The general hardness replaces the zero-latency edges of $B^k$ by parallel edges whose latencies jump from $0$ to $1$ and then to a large constant within a small window around a capacity $a_j$, encoding an instance of Partition. Some subgraph has common latency $1$ when the partition exists, and every subgraph has latency at least $\lfloor n/2 \rfloor$ otherwise.

Key unstated prerequisites needed before this node is ready for formalization:

- Wardrop equilibria of single-commodity networks, their existence, the uniqueness of the common path latency, and the identity $C(f) = r L$.
- The characterization of equilibria by shortest-path distances and the existence of an acyclic equilibrium flow.
- NP-completeness of the two vertex-disjoint directed paths problem and of Partition, and an explicit finite encoding of the piecewise-linear latency functions used in the reduction.

## Depends on

- [Wardrop equilibrium](is-wardrop.md)
- [Braess's paradox](braess-paradox.md)
- [Price of anarchy 4/3 for affine latencies](cost-le-of-affine.md)

## Proof depends on

- [Wardrop equilibrium](is-wardrop.md)
- [Braess's paradox](braess-paradox.md)
- [Price of anarchy 4/3 for affine latencies](cost-le-of-affine.md)
- [Existence of Wardrop equilibria](exists-is-wardrop.md)

## Sources

- Tim Roughgarden, "On the severity of Braess's Paradox: Designing networks for selfish users is hard", *Journal of Computer and System Sciences* 72(5), 2006, 922–953, [https://doi.org/10.1016/j.jcss.2005.05.009](https://doi.org/10.1016/j.jcss.2005.05.009) (main theorems, stated in the abstract).
- Tim Roughgarden, "Designing Networks for Selfish Users is Hard", full version dated January 13, 2002, author's website, [https://timroughgarden.org/papers/nd_hard_full.pdf](https://timroughgarden.org/papers/nd_hard_full.pdf) (Section 2 for the model and Lemmas 2.3–2.6; Proposition 3.1, Corollaries 3.2 and 3.4 and Theorem 3.3; Theorem 4.1, Proposition 4.2, Theorem 4.3, Corollary 4.4 and Remark 1).
