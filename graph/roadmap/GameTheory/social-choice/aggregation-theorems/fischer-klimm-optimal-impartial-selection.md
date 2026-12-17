# Fischer–Klimm: the permutation mechanism is an optimal impartial selection mechanism

The permutation mechanism, which scans agents in random order and lets the current agent replace the incumbent candidate when its nominations from earlier agents, not counting the incumbent's, reach the incumbent's score, is impartial and selects an agent of expected in-degree at least half the maximum; no impartial mechanism does better.

**Theorem (Fischer and Klimm, 2015).** For $n \ge 1$ let $\mathcal G_n$ be the set of directed graphs on $N = \{1, \dots, n\}$ without loops, an edge $(j, i)$ meaning that $j$ nominates $i$; vertices may have any out-degree, including $0$. For $S \subseteq N$ let $\delta^-_S(i)$ be the number of edges into $i$ from vertices of $S$, let $\delta^-(i) = \delta^-_N(i)$ and $\Delta(G) = \max_i \delta^-(i)$. A *selection mechanism* maps each $G \in \mathcal G_n$, for every $n$, to a probability distribution on $N$. It is *impartial* if for all $G = (N, E)$, $G' = (N, E')$ and every $i \in N$ with $E \setminus (\{i\} \times N) = E' \setminus (\{i\} \times N)$, vertex $i$ is selected with the same probability under $G$ and $G'$. It is *$\alpha$-optimal* on a class $\mathcal G'$ of graphs if $\mathbb E_{i \sim f(G)}[\delta^-(i)] \ge \alpha \, \Delta(G)$ for every $G \in \mathcal G'$ with $\Delta(G) > 0$. The *permutation mechanism* draws a uniformly random ordering $\pi_1, \dots, \pi_n$ of $N$, sets the candidate $i^* = \pi_1$ with score $d^* = 0$, and for $j = 2, \dots, n$, writing $P_j = \{\pi_1, \dots, \pi_{j-1}\}$: if $\delta^-_{P_j \setminus \{i^*\}}(\pi_j) \ge d^*$, it sets $i^* = \pi_j$ and $d^* = \delta^-_{P_j}(\pi_j)$; it returns the final $i^*$. Thus a challenger's count omits the nominations cast by the incumbent, a newly installed candidate keeps its count from all earlier vertices, and ties go to the challenger.

1. The permutation mechanism is impartial and $\tfrac12$-optimal on all loopless directed graphs.
2. For every impartial selection mechanism there is a graph $G$ with $\Delta(G) > 0$ on which the expected in-degree of the selected vertex is at most $\Delta(G)/2$; hence no impartial mechanism is $\alpha$-optimal for any $\alpha > \tfrac12$.
3. For every $k \ge 2$ the source's $k$-partition mechanism is $\tfrac{k-1}{2k}$-optimal.
4. On the class $\mathcal G^+$ of graphs in which every vertex has out-degree at least $1$ (no abstentions), the permutation mechanism is $\tfrac{7}{12}$-optimal, and for $n \ge 3$ every impartial mechanism that is $\alpha$-optimal on the graphs of $\mathcal G^+$ with $n$ vertices satisfies $\alpha \le \tfrac34$ if $n = 3$ and $\alpha \le \tfrac{3n-1}{4n}$ if $n \ge 4$. The small cases are degenerate: for $n = 1$ the class is empty, since a single vertex cannot nominate without a loop, and for $n = 2$ its only graph has both arcs, on which every mechanism selects a vertex of in-degree $1 = \Delta$ and is $1$-optimal.

## Expansion

Impartiality holds because a vertex's outgoing edges are never used while it can still be selected: before its turn only earlier vertices' edges are counted, at its turn its own edges do not enter the comparison, while it is the incumbent its edges are excluded from every challenger's count, and once it is displaced it can never become the candidate again. For $\tfrac12$-optimality, the permutation and $k$-partition mechanisms agree whenever every part of the random $k$-partition has at most one vertex, an event of probability at least $(k-n)^n / k^n$ for $k \ge n$; combined with the $\tfrac{k-1}{2k}$ bound for the $k$-partition mechanism and letting $k \to \infty$ this gives $\tfrac12$. The upper bound symmetrizes an arbitrary impartial mechanism, which preserves impartiality and the approximation guarantee, and compares a graph with two mutually nominating vertices, where symmetry forces probability at most $\tfrac12$ on one of them, with the graph obtained by deleting that vertex's nomination, where impartiality keeps its probability and it becomes the only vertex with positive in-degree. The bounds without abstentions come from a refined adversarial analysis and from dual solutions of a linear program over symmetric impartial mechanisms.

Key unstated prerequisites needed before this node is ready for formalization:

- Selection mechanisms as families of maps from loopless digraphs to distributions on vertices, impartiality, and $\alpha$-optimality over graphs with positive maximum in-degree.
- Symmetrization by a uniformly random relabelling and the lemma that it preserves impartiality and $\alpha$-optimality.
- The $k$-partition mechanism and its $\tfrac{k-1}{2k}$ guarantee, and the coupling of the permutation mechanism with it on partitions into singletons.

## Depends on

None.

## Proof depends on

- [Alon–Fischer–Procaccia–Tennenholtz: impartial selection of agents from an approval graph](alon-et-al-impartial-selection.md)

## Sources

- Felix Fischer and Max Klimm, "Optimal impartial selection", SIAM Journal on Computing 44(5) (2015), 1263–1285, [https://doi.org/10.1137/140995775](https://doi.org/10.1137/140995775) (main results; numbered locators on the next bullet).
- Felix Fischer and Max Klimm, "Optimal impartial selection", arXiv version, [https://arxiv.org/abs/1310.8631v1](https://arxiv.org/abs/1310.8631v1) (model and Lemma 1 in Section 2; upper bound $\tfrac12$ in Section 3; Theorem 3 for the $k$-partition mechanism; permutation mechanism, Figure 4 and Theorem 4 in Section 5; Theorems 5 and 6 in Section 6 for graphs without abstentions).
