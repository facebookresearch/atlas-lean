# Rossman's theorem: k-clique needs AC⁰ circuits of size ω(n^{k/4})

Rossman proved that for every fixed $k \ge 3$ and every fixed depth, unbounded fan-in circuits deciding whether an $n$-vertex graph contains a $k$-clique need more than order $n^{k/4}$ gates.

**Theorem (Rossman, 2008).** Size convention: circuits have unbounded fan-in $\wedge$ and $\vee$ gates with negations only at the inputs, and size is the number of gates. For every fixed $k \ge 3$ and every fixed depth $d \ge 1$, every family of depth-$d$ circuits $C_n$ that decide, given the $\binom{n}{2}$ adjacency bits of a graph on $n$ vertices, whether the graph contains a clique on $k$ vertices has size $\omega(n^{k/4})$ (that is, $|C_n|/n^{k/4} \to \infty$).

## Expansion

Rossman first proves an average-case statement (his Theorem 1.1): for fixed depth $d$, fixed $k$, $t > 1/2$ and $0 < \alpha \le 1/(2t - 1)$, every depth-$d$ circuit family $f$ of size $O(n^t)$ satisfies $\Pr[f(G) = f(G \cup K_A)] \to 1$, where $G \sim G(n, n^{-\alpha})$ and $K_A$ is the clique on a uniformly random $k$-set $A$ of vertices, drawn independently (a coupled draw). This range of $\alpha$ is not in itself below the $k$-clique threshold (for example $k = 4$, $t = 1$, $\alpha = 1/2$); $G(n, n^{-\alpha})$ has no $k$-clique with probability tending to one exactly when $\alpha > 2/(k - 1)$. For $k \ge 4$ the worst-case Theorem 1.2 follows by taking $t = k/4 > 1/2$ and $\alpha = 1/(2t - 1) = 2/(k - 2)$, which exceeds $2/(k - 1)$: then $G$ has no $k$-clique and $G \cup K_A$ has one, both with probability tending to one, so a circuit deciding $k$-clique would have $\Pr[f(G) = f(G \cup K_A)] \to 0$. The case $k = 3$ is treated separately in the source by an elementary argument. The average-case proof is an induction over the circuit that bounds, for every gate, a clique-sensitive core of bounded size (Lemma 3.6 of the source), combined with random restrictions of the edge variables and a union bound over gates (Sections 4–5 of the source).

Key unstated prerequisites needed before this node is ready for formalization:

- Fixed-depth circuits with unbounded fan-in and gate-count size.
- Random graphs $G(n, n^{-\alpha})$, the $k$-clique threshold $\alpha = 2/(k-1)$ and planted cliques, with the parameter conditions $t > 1/2$, $0 < \alpha \le 1/(2t-1)$ of Rossman's Theorem 1.1.
- The bounded clique-sensitive core lemma (Lemma 3.6 of the source), random restrictions of edge variables and the union bound over gates.

## Depends on

- [Parity is not in AC0](../lower-bounds-for-ac0-circuits/parity-not-in-ac0.md)

## Proof depends on

- [Parity is not in AC0](../lower-bounds-for-ac0-circuits/parity-not-in-ac0.md)
- [Håstad's switching lemma](../lower-bounds-for-ac0-circuits/hastad-s-switching-lemma.md)

## Sources

- B. Rossman, "On the constant-depth complexity of k-clique", Proceedings of the 40th Annual ACM Symposium on Theory of Computing (STOC 2008), 721–730, [doi:10.1145/1374376.1374480](https://doi.org/10.1145/1374376.1374480) (Theorem 1.1 (average case: size $O(n^t)$, $t > 1/2$, $0 < \alpha \le 1/(2t-1)$), Lemma 3.6 and Sections 4–5 (proof), and Theorem 1.2 (worst case), with the choice $t = k/4$, $\alpha = 2/(k-2)$ in the proof of Theorem 1.2 for $k \ge 4$).
