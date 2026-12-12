# Saks–Yu: weak monotonicity suffices for truthfulness on convex domains

For a social choice function with finitely many outcomes whose domain of valuation profiles is convex, weak monotonicity, the absence of profitable two-report swaps for any single player, is necessary and sufficient for implementability by payments in dominant strategies.

**Theorem (Saks and Yu, 2005).** Let $A$ be a finite set of outcomes and $P$ a finite set of players; a valuation profile is a matrix $v = (v_i(a))_{i \in P,\, a \in A}$ of reals, and a social choice function is a map $f : D \to A$ on a domain $D \subseteq \mathbb R^{P \times A}$. The function $f$ is *truthful* (implementable in dominant strategies) if there are payment functions $p_i : D \to \mathbb R$ such that for every player $i$ and all $v, v' \in D$ that differ only in row $i$, $v_i(f(v)) - p_i(v) \ge v_i(f(v')) - p_i(v')$. It is *weakly monotone* if for every player $i$ and all such $v, v'$, with $a = f(v)$ and $b = f(v')$,

$$
v_i(a) - v_i(b) \ge v'_i(a) - v'_i(b).
$$

If $D$ is convex, then $f$ is truthful if and only if it is weakly monotone. Equivalently, for a *single-player function* $f : D \to A$ on a convex set $D \subseteq \mathbb R^A$ with image $A$, let $\delta_{ab} = \inf\{x(a) - x(b) : x \in f^{-1}(a)\}$ (possibly $-\infty$) be the weight of the edge $a \to b$ of the complete directed *outcome graph* on $A$; if every directed two-cycle has nonnegative weight ($\delta_{ab} + \delta_{ba} \ge 0$), then every directed cycle has nonnegative weight. No condition on ties or on the shape of the sets $f^{-1}(a)$ is imposed; outcomes outside the image of a single-player function are discarded.

## Expansion

Necessity is immediate, and truthfulness is equivalent to truthfulness of every *local* subfunction, in which all rows but one are fixed (Proposition 2); such a subfunction is a single-player function on a section of $D$, which is convex. A single-player function is truthful if and only if its outcome graph has no negative cycle (Lemma 3, due to Rochet and rediscovered by Rozenshtrom and by Gui, Muller and Vohra), which reduces the theorem to the single-player statement (Theorem 4).

The proof of Theorem 4 first replaces $D$ by its closure, extending $f$ without changing the $\delta_{ab}$ (Section 2). It then works with closed polyhedra $R_a = \{v : v(a) - v(b) \ge \delta_{ab} \text{ for all } b\}$, which contain $f^{-1}(a)$; the sets $D_a = R_a \cap D$ are closed and convex and cover $D$, and by the two-cycle condition every $v \in D_a \cap D_b$ satisfies $v(a) - v(b) = \delta_{ab} = -\delta_{ba}$ (Proposition 5). These sets, not the possibly irregular sets $f^{-1}(a)$, carry the geometry. Paths $(a_1, \dots, a_k)$ with $D_{a_l} \cap D_{a_{l+1}} \ne \emptyset$ are *admissible*, and *straight* if one line meets these intersections in order; using convexity, the proof shows that straight paths exist between any two outcomes and all have the same $\delta$-cost $\rho_{bc}$, that $\rho_{bc} \le \delta_{bc}$ and $\rho_{bc} + \rho_{cb} = 0$, and that $\rho_{ab} + \rho_{bc} \ge \rho_{ac}$ (Lemma 15), so that the $\rho$-cost of every directed cycle is $0$. Hence every cycle has $\delta$-cost at least its $\rho$-cost, which is $0$; in fact $\rho_{bc}$ is the minimum $\delta$-cost of a $(b, c)$-path (Corollary 17).

Key unstated prerequisites needed before this node is ready for formalization:

- Social choice functions on domains of valuation matrices, payments, and dominant-strategy truthfulness.
- Weak monotonicity, local subfunctions, and the outcome graph of a single-player function.
- The nonnegative-cycle characterization of truthfulness (Rochet's theorem).
- Closures of convex sets, the polyhedral covering by the sets $D_a$, and the admissible and straight path arguments.

## Depends on

- [Weak monotonicity and cyclic monotonicity of social choice rules](../dsic-characterizations/weak-monotonicity-and-cyclic-monotonicity-of-social-choice-rules.md)

## Proof depends on

- [Weak monotonicity and cyclic monotonicity of social choice rules](../dsic-characterizations/weak-monotonicity-and-cyclic-monotonicity-of-social-choice-rules.md)
- [Rochet's characterization of implementability](../dsic-characterizations/implementable-rules-are-weakly-monotone-cyclic-monotonicity-characterizes-implem.md)

## Sources

- Michael Saks and Lan Yu, "Weak monotonicity suffices for truthfulness on convex domains", *Proceedings of the 6th ACM Conference on Electronic Commerce (EC 2005)*, 2005, 286–293, [https://doi.org/10.1145/1064009.1064040](https://doi.org/10.1145/1064009.1064040) (main theorem).
- Michael Saks and Lan Yu, "Weak monotonicity suffices for truthfulness on convex domains", authors' version dated January 10, 2005, [https://sites.math.rutgers.edu/~saks/PUBS/truthful.ecsub.pdf](https://sites.math.rutgers.edu/~saks/PUBS/truthful.ecsub.pdf) (Theorem 1 and Proposition 2 in Section 1; the outcome graph, Lemma 3 and Theorem 4 in Section 1.2; Section 2; Proposition 5 in Section 3; Lemmas 12, 13 and 15 and Corollaries 16–17 in Section 6; numbering of this version).
