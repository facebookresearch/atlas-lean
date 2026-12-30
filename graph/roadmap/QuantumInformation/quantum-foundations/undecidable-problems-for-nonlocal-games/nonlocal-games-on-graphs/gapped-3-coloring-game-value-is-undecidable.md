# The gapped promise problem for the quantum synchronous 3-coloring value q/qa is undecidable

In the quantum and quantum-approximate models, no algorithm decides, given a graph and a threshold $\alpha$ that may depend on the graph, whether the synchronous value of the graph's 3-coloring game equals 1 or is less than $\alpha$, given that one holds.

**Theorem (Harris).** For each $t \in \{q, qa\}$, the following promise problem is undecidable: given a finite simple undirected graph $G$ without loops and with at least one edge, and a rational $\alpha \in (0, 1)$, promised that the [synchronous $t$-value](synchronous-values-of-the-3-coloring-game.md) $\omega_t^s(\operatorname{Hom}(G, K_3), \pi_{\mathrm{edges}})$ of its 3-coloring game either equals $1$ or is less than $\alpha$, decide which case holds (the proof of Theorem 6.3 of the source).

The two models give the same value, since $C_{qa}^s(n, m)$ is the closure of $C_q^s(n, m)$. The threshold depends on the instance: the proof reduces a synchronous game with $n$ questions and $m$ answers to a graph $G_\lambda$ with $\alpha = 1 - (\varepsilon / h(n, 2^m))^2$, where $\varepsilon$ is the fixed gap of the starting problem and $h$ is the polynomial of Theorem 5.13, so it gives no single $\alpha$ for all graphs, although Theorem 6.3 of the source is worded with one. The source also states the result for $t = qc$; its proof takes the undecidability of the gapped problem for the commuting-operator value from the result of Ji, Natarajan, Vidick, Wright and Yuen, which concerns the tensor-product value, so the cited proof does not cover $t = qc$.

## Depends on

- [Synchronous values of the 3-coloring game](synchronous-values-of-the-3-coloring-game.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Approximating the entangled value of a nonlocal game is undecidable](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-provers-and-the-halting-problem/entangled-value-is-uncomputable.md)
- [The 3-coloring graph associated with a synchronous game](synchronous-game-coloring-graph.md)
- [A tracial edge-loss bound for color-symmetric strategies](color-symmetric-edge-loss-bound.md)
- [A tracial bound for compressed losing-answer products](compressed-losing-answer-bound.md)
- [A lower bound on synchronous game value from the 3-coloring value](synchronous-value-transfer.md)

## Expansion

The [graph construction](synchronous-game-coloring-graph.md) gives the computable map for $n\ge2$ and $m\ge3$. The [edge-loss estimate](color-symmetric-edge-loss-bound.md) bounds the edge contributions used in the reverse transfer.

The perfect-strategy direction requires the implication from synchronous $qa$ value $1$ for the original game to a perfect $qa$ strategy for the coloring game. Harris’s graph homomorphism universality result and the Kim–Paulsen–Schafhauser identity $\overline{C_q^s(n,m)}=C_{qa}^s(n,m)$ remain unexpanded. The closure identity also gives equality of the two synchronous values by continuity of the winning probability.

The existing entangled-value undecidability dependency must be connected to the synchronous starting promise with uniform question pairs, a fixed rational gap $\varepsilon_0\in(0,1)$, and the size hypotheses of the graph construction. The final reduction uses a polynomial $P$ with natural-number coefficients that dominates $h$ and is at least $1$ on the relevant inputs. Its threshold is the computable rational $\alpha=1-(\varepsilon_0/P(n,2^m))^2$. The perfect-strategy implication gives coloring value $1$ in the yes case; in the no case, coloring value at least $\alpha$ would force game value at least $1-\varepsilon_0$, contradicting the strict starting promise. The threshold is instance-dependent, and this reduction does not establish the commuting-operator case.

## Sources

- Samuel J. Harris, "Approximate quantum 3-colorings of graphs and the quantum Max 3-Cut problem", *Communications in Mathematical Physics* 407(5):91, 2026, doi:[10.1007/s00220-026-05585-6](https://doi.org/10.1007/s00220-026-05585-6). Numbering of the version read, arXiv:2412.19405v1: Theorem 6.3, Theorem 5.13 and Section 6.
