# Alon–Fischer–Procaccia–Tennenholtz: impartial selection of agents from an approval graph

When $k$ of $n$ agents are selected from a directed approval graph and each agent cares only about being selected, no deterministic impartial mechanism has a finite approximation ratio for the total in-degree, while the random two-way partition mechanism is impartial and achieves ratio at most $4$.

**Theorem (Alon, Fischer, Procaccia and Tennenholtz, 2011).** Let $N = \{1, \dots, n\}$ with $n \ge 2$, and let $k \in \{1, \dots, n - 1\}$. The inputs are the loopless directed graphs $G = (N, E)$ on $N$, with $E \subseteq \{(i, j) : i \ne j\}$, an edge $(i, j)$ meaning that agent $i$ approves agent $j$; an agent may have any number of outgoing edges, including none. Loops must be excluded: with a single loop at agent $n$ and $k = 1$, the $2$-partition mechanism below selects agent $n$ only with probability $2^{-n}(1 + 1/n)$, since every external approval score is $0$. Write $\deg(i, G)$ for the in-degree of $i$ and $\mathcal S_k$ for the set of $k$-element subsets of $N$. A *deterministic $k$-selection mechanism* is a map $f$ from graphs to $\mathcal S_k$, and a *randomized* one maps each graph to a probability distribution on $\mathcal S_k$. Agent $i$'s utility is the probability that it is selected. The mechanism is *strategyproof* (impartial) if for every agent $i$ and all graphs $G, G'$ that differ only in the edges leaving $i$, agent $i$ is selected with the same probability under $G$ and under $G'$; it is *group strategyproof* if for every set $S$ of agents and all $G, G'$ differing only in edges leaving $S$, some $i \in S$ is selected under $G'$ with probability at most its probability under $G$, so that no joint misreport by $S$ strictly benefits all of its members. It has *approximation ratio* $\alpha$ if for every graph $G$

$$
\max_{S \in \mathcal S_k} \sum_{i \in S} \deg(i, G) \le \alpha \cdot \mathbb E_{S \sim f(G)}\Big[\sum_{i \in S} \deg(i, G)\Big],
$$

which constrains only graphs with at least one edge. The *random $m$-partition mechanism* assigns every agent independently and uniformly at random to one of $m$ sets $S_1, \dots, S_m$, picks a uniformly random set $T \subseteq \{1, \dots, m\}$ of size $k - m \lfloor k/m \rfloor$, selects from each $S_t$ the $\lceil k/m \rceil$ agents (if $t \in T$) or $\lfloor k/m \rfloor$ agents (if $t \notin T$) with the most incoming edges from $N \setminus S_t$, ties broken lexicographically and the whole of $S_t$ taken if it is too small, and finally, if fewer than $k$ agents were selected, adds the missing number uniformly at random among the agents not yet selected. For $k = 1$ and $m = 2$ this chooses one of $S_1, S_2$ by a fair coin and selects its agent with the most approvals from the other set, or a uniformly random agent if the chosen set is empty.

1. No deterministic strategyproof $k$-selection mechanism has a finite approximation ratio: for every such mechanism there is a graph with at least one edge on which it selects a set of total in-degree $0$.
2. For every $m$ the random $m$-partition mechanism is strategyproof; with $m = 2$ its approximation ratio is at most $4$, and with $m$ of order $k^{1/3}$ it is $1 + O(k^{-1/3})$.
3. Every randomized strategyproof $k$-selection mechanism has approximation ratio at least $1 + 1/(k^2 + k - 1)$; for $k = 1$ this is $2$.
4. Every randomized group strategyproof $k$-selection mechanism has approximation ratio at least $(n - 1)/k$.

For $k = 1$ the bound $4$ of part 2 is tight for the $2$-partition mechanism up to an additive $O(2^{-n})$, on the graph with the single edge $(1, n)$.

## Expansion

For part 1, let $f$ be deterministic and strategyproof, and let agent $n$ be unselected on the empty graph. On the stars with centre $n$, coded as vectors $x \in \{0, 1\}^{n-1}$, a finite ratio forces $n \in f(x)$ for every $x \ne 0$, and strategyproofness pairs $x$ with $x + e_i$, so every agent $i < n$ is selected on an even number of stars. Then $\sum_x |f(x)| = k 2^{n-1}$ is even, while counting membership agent by agent gives an odd number, $2^{n-1} - 1$ for agent $n$ plus even numbers for the others. In part 2, once the partition and $T$ are fixed, the agents selected from $S_t$ depend only on edges from outside $S_t$ and the number of agents selected from each part, and hence the number of top-up slots, does not depend on the graph. The top-up rule, a uniformly random choice among the agents not yet selected, is fixed in advance; the set it samples from depends on the reports, but for an agent $i$ not selected from its own part, its chance of being added equals the number of slots divided by the number of unselected agents, which does not depend on the graph. Together this gives strategyproofness; the ratio bound is an expectation calculation over the random partition. Part 3 uses a directed cycle on $k + 1$ agents, one of which is selected with probability at most $k/(k+1)$ and may delete its outgoing edge, and part 4 starts from two agents each selected with probability at most $k/(n-1)$ on the empty graph and adds edges between them.

Key unstated prerequisites needed before this node is ready for formalization:

- Probability distributions over $k$-subsets and expected total in-degree, with the ratio stated as an inequality so that edgeless graphs impose no constraint.
- The precise random $m$-partition mechanism, including the random set $T$, lexicographic tie-breaking, and the uniform top-up step that keeps the output a $k$-set when a part is too small or empty.
- The parity argument over $\{0, 1\}^{n-1}$ for part 1, and the expectation estimates over random partitions for part 2.

## Depends on

None.

## Proof depends on

None.

## Sources

- Noga Alon, Felix Fischer, Ariel D. Procaccia and Moshe Tennenholtz, "Sum of us: strategyproof selection from the selectors", Proceedings of the 13th Conference on Theoretical Aspects of Rationality and Knowledge (TARK XIII), ACM (2011), 101–110, [https://doi.org/10.1145/2000378.2000390](https://doi.org/10.1145/2000378.2000390) (main results; numbered locators on the next bullet).
- Noga Alon, Felix Fischer, Ariel D. Procaccia and Moshe Tennenholtz, "Sum of us: strategyproof selection from the selectors", arXiv version, [https://arxiv.org/abs/0910.4699v1](https://arxiv.org/abs/0910.4699v1) (model in Section 2; Theorem 3.1 for part 1; Theorem 4.1 and the random $m$-partition mechanism in Section 4 for part 2; Theorem 4.2 and its proof for part 3; Theorem 4.4 for part 4).
