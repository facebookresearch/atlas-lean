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

## Expansion

The [graph construction](synchronous-game-coloring-graph.md) gives the computable map for $n\ge2$ and $m\ge3$. The [edge-loss estimate](color-symmetric-edge-loss-bound.md) bounds the edge contributions used in the reverse transfer.

The compressed losing-answer estimate (Lemma 5.10) remains a proof obligation. There exist absolute constants $K,L>0$, independent of the game, the algebra, the trace, the projections and the loss parameter, with the following property. Let $\mathcal G=(I,O,\lambda)$ be synchronous with $I=\{1,\ldots,n\}$, $O=\{1,\ldots,m\}$, $n\ge2$, and $m\ge3$. Write $D=\{(a,b,x,y)\in O^2\times I^2:\lambda(a,b,x,y)=0\}$. Let $A,B,C$ be the control-triangle vertices and $\widehat v(a,x)$ the answer vertices of $G_\lambda$. In a von Neumann algebra $M$ with faithful normal tracial state $\tau$, take pairwise orthogonal projections $P_{1,u},P_{2,u},P_{3,u}$ summing to $1$ at each vertex $u$. Suppose that $p(c,d\mid u,v)=\tau(P_{c,u}P_{d,v})$ wins the 3-coloring game with probability at least $1-\delta$ under the uniform distribution on ordered adjacent pairs, where $\delta>0$, and that for each vertex pair $(u,v)$ the correlation depends on $(c,d)$ only through whether $c=d$. Let $\Sigma$ be the six ordered permutations of $(1,2,3)$. For $\sigma=(i,j,k)\in\Sigma$, set $S_\sigma=P_{i,A}P_{j,B}P_{k,C}P_{j,B}P_{i,A}$ and $T_{a,x,\sigma}=S_\sigma P_{i,\widehat v(a,x)}S_\sigma$. With $\|X\|_2=\tau(X^*X)^{1/2}$, the estimate is

$$
\sum_{(a,b,x,y)\in D}\sum_{\sigma,\rho\in\Sigma}\|T_{a,x,\sigma}T_{b,y,\rho}\|_2\le (K|D|+L)|E(G_\lambda)|\delta^{1/4}.
$$

The proof of Lemma 5.10 uses Lemma 5.2 for the idempotence defects of the control-triangle compressions and for their products at distinct color permutations, and Lemma 5.7(2) for the losing-answer products at the same permutation. These two lemmas and the supporting estimates in Propositions 2.1–2.5, 5.1 and 5.3 and Lemmas 5.4–5.6 remain unexpanded.

The projection rounding in Lemma 2.7, the strategy reconstruction estimate in Theorem 5.11, and the model-preserving transfer in Theorem 5.13 remain unexpanded. The required value bound under the uniform distribution $\pi_u$ on ordered question pairs is that a synchronous coloring value at least $1-\delta$ implies a synchronous game value at least $1-h(n,2^m)\sqrt{\delta}$ for a polynomial $h$ in two variables. Passing from strategies to values must not assume that the quantum supremum is attained.

The perfect-strategy direction requires the implication from synchronous $qa$ value $1$ for the original game to a perfect $qa$ strategy for the coloring game. Harris’s graph homomorphism universality result and the Kim–Paulsen–Schafhauser identity $\overline{C_q^s(n,m)}=C_{qa}^s(n,m)$ remain unexpanded. The closure identity also gives equality of the two synchronous values by continuity of the winning probability.

The existing entangled-value undecidability dependency must be connected to the synchronous starting promise with uniform question pairs, a fixed rational gap $\varepsilon_0\in(0,1)$, and the size hypotheses of the graph construction. The final reduction uses a polynomial $P$ with natural-number coefficients that dominates $h$ and is at least $1$ on the relevant inputs. Its threshold is the computable rational $\alpha=1-(\varepsilon_0/P(n,2^m))^2$. The perfect-strategy implication gives coloring value $1$ in the yes case; in the no case, coloring value at least $\alpha$ would force game value at least $1-\varepsilon_0$, contradicting the strict starting promise. The threshold is instance-dependent, and this reduction does not establish the commuting-operator case.

## Sources

- Samuel J. Harris, "Approximate quantum 3-colorings of graphs and the quantum Max 3-Cut problem", *Communications in Mathematical Physics* 407(5):91, 2026, doi:[10.1007/s00220-026-05585-6](https://doi.org/10.1007/s00220-026-05585-6). Numbering of the version read, arXiv:2412.19405v1: Theorem 6.3, Theorem 5.13 and Section 6.
