# Vondrák: continuous greedy gives the optimal 1 − 1/e for submodular welfare with value queries

For combinatorial auctions with monotone submodular utilities accessed only by value queries, a randomized polynomial-time continuous greedy algorithm achieves expected welfare (1 − 1/e − o(1)) times the optimum, and with pipage rounding the same factor holds for monotone submodular maximization over any matroid.

**Theorem (Vondrák, 2008).** Let $f : 2^X \to \mathbb R_{\ge 0}$ be monotone and submodular, given by a value oracle, let $N = |X|$, and let $F(y) = \mathbb E[f(\hat y)]$ for $y \in [0,1]^X$, where $\hat y$ contains each $j$ independently with probability $y_j$.

1. (fractional stage) For a matroid $\mathcal M = (X, \mathcal I)$ given by a membership oracle, with matroid polytope $P(\mathcal M)$ and $\mathrm{OPT} = \max_{S \in \mathcal I} f(S)$, the Continuous Greedy Algorithm with step $\delta = 1/N^2$, which in each of $1/\delta$ steps estimates $\mathbb E[f(R \cup \{j\}) - f(R)]$ for every $j$ by averaging $N^5$ samples and moves $y$ by $\delta$ times the indicator of a maximum-weight independent set, returns $y(1) \in P(\mathcal M)$ with $F(y(1)) \ge (1 - 1/e)(1 - 2/N)\,\mathrm{OPT}$, except with probability exponentially small in $N$.
2. (matroid) Rounding $y(1)$ by pipage rounding yields, in polynomial time and with high probability, an independent set $S$ with $f(S) \ge (1 - 1/e - o(1))\,\mathrm{OPT}$, where $o(1)$ is polynomially small in $N$.
3. (submodular welfare) For $n$ players with monotone submodular utilities $w_i : 2^Q \to \mathbb R_{\ge 0}$ on a set $Q$ of $m$ items, given by value oracles, the Continuous Greedy Algorithm for Submodular Welfare (step $\delta = 1/(mn)^2$, $(mn)^5$ samples per estimate, and finally each item $j$ given independently to player $i$ with probability $y_{ij}(1)$) runs in polynomial time and outputs an allocation whose expected welfare is at least $(1 - 1/e - o(1))\,\mathrm{OPT}$, where $o(1) \to 0$ as $mn \to \infty$; the analysis of item 1 applies with $N = mn$, so that, conditionally on the fractional stage, the expected welfare is at least $(1 - 1/e)(1 - 2/(mn))\,\mathrm{OPT}$ outside an event of probability exponentially small in $mn$.

The source remarks that a more careful analysis removes the error term, giving a clean factor $1 - 1/e$; it sketches this refinement. Value queries suffice; no demand oracle is used.

## Expansion

The analysis follows an idealized continuous process (Section 3, not formally needed): the particle $y(t)$ moves in the direction $v(y) = \arg\max_{v \in P} v \cdot \nabla F(y)$, and because $F$ is concave along nonnegative directions, $\frac{d}{dt} F(y(t)) \ge \mathrm{OPT} - F(y(t))$, so $F(y(1)) \ge (1 - 1/e)\mathrm{OPT}$. The algorithm discretizes time with step $\delta$ and replaces the gradient by sampled estimates of $\mathbb E[f_R(j)]$; Lemma 4.1 ($\mathrm{OPT} \le F(y) + \max_{I \in \mathcal I} \sum_{j \in I} \mathbb E[f_R(j)]$) and Chernoff bounds on the estimates give a per-step gain of at least $\delta(\widetilde{\mathrm{OPT}} - F(y(t)))$ with $\widetilde{\mathrm{OPT}} = (1 - 2/N)\mathrm{OPT}$, hence item 1 by induction over the $1/\delta$ steps (Lemma 4.2).

The rounding in item 2 is pipage rounding, introduced by Ageev and Sviridenko and adapted to matroid polytopes by Călinescu, Chekuri, Pál and Vondrák; the source uses it as a black box (Lemma 2.2): given $y \in P(\mathcal M)$, it returns $S \in \mathcal I$ with $f(S) \ge (1 - o(1))F(y)$ with high probability. For welfare, $X = P \times Q$, $f(S) = \sum_i w_i(S_i)$ and the partition matroid allows at most one copy of each item; there the independent random allocation of item 3 has expected welfare exactly $F(y)$, so no pipage rounding is needed. The threshold $1 - 1/e$ is optimal for value queries by the lower bound of Mirrokni, Schapira and Vondrák.

Key unstated prerequisites needed before this node is ready for formalization:

- Monotone submodular set functions, value oracles, matroids with membership oracles and matroid polytopes.
- The multilinear extension $F$, its monotonicity and concavity along nonnegative directions.
- Sampling estimates of expected marginal values with Chernoff bounds, and the discretized induction over time steps.
- Pipage rounding for matroid polytopes, used as a black box, and the reduction of submodular welfare to a partition matroid.

## Depends on

- [Value Query](../combinatorial-auctions/value-query.md)
- [Normalized monotone valuations with diminishing marginal values are XOS](../combinatorial-auctions/is-xos-of-diminishing-marginal.md)

## Proof depends on

- [Value Query](../combinatorial-auctions/value-query.md)
- [Normalized monotone valuations with diminishing marginal values are XOS](../combinatorial-auctions/is-xos-of-diminishing-marginal.md)

## Sources

- Jan Vondrák, "Optimal approximation for the submodular welfare problem in the value oracle model", *Proceedings of the 40th Annual ACM Symposium on Theory of Computing (STOC 2008)*, 2008, 67–74, [https://doi.org/10.1145/1374376.1374389](https://doi.org/10.1145/1374376.1374389) (Definition 2.1, Lemma 2.2 and the reduction in Section 2; the continuous greedy process in Section 3; Lemmas 4.1–4.2 and the Continuous Greedy Algorithm in Section 4; Theorem 5.1 and its remarks in Section 5), read in the author's version, [https://theory.stanford.edu/~jvondrak/data/submod-value.pdf](https://theory.stanford.edu/~jvondrak/data/submod-value.pdf).
- Gruia Călinescu, Chandra Chekuri, Martin Pál and Jan Vondrák, "Maximizing a Submodular Set Function Subject to a Matroid Constraint (Extended Abstract)", *Integer Programming and Combinatorial Optimization (IPCO 2007)*, Lecture Notes in Computer Science 4513, 2007, 182–196, [https://doi.org/10.1007/978-3-540-72792-7_15](https://doi.org/10.1007/978-3-540-72792-7_15) (pipage rounding for matroid polytopes, used as Lemma 2.2 of the 2008 paper).
