# Equivalence of merge and construction widths

Dreier and Toruńczyk's Lemma 3.3 states that for every construction sequence of a nonempty finite simple graph $G$ there is a merge sequence of $G$ of the same radius-$r$ width for all $r\in\mathbb N\cup\{\infty\}$, and conversely. In particular, for each such $r$, the minimum construction-sequence width is exactly $\mathrm{mw}_r(G)$.

## Proof sketch for equality of the minima

On a one-vertex graph the initial construction state is already final: there is one part and no pair to resolve. Its width is $1$ at every radius, matching the one-state merge sequence under the convention of counting its sole state.

**From construction to merge.** Record the current partition $\mathcal P_t$ and the set $R_t$ of all resolved pairs at each step. Between any two parts the still-unresolved pairs must agree in $G$: once their endpoints are in these parts, no later merge can separate them, and a resolution decides them together. This gives the homogeneity condition of a merge sequence. At a resolution $\mathcal P_{t-1}=\mathcal P_t$; at a merge $R_{t-1}=R_t$. Thus the offset pair $(\mathcal P_{t-1},R_t)$ used to measure width is an actual construction state in either case.

**From merge to construction.** At the start of stage $t$, the current partition is $\mathcal P_t$ and the pairs already resolved form a subset of $R_t$. For each $A,B\in\mathcal P_t$ with $AB\subseteq R_{t+1}$, resolve their remaining pairs according to their common adjacency in $G$. Then perform binary merges within each part of $\mathcal P_{t+1}$ until that partition is reached. To see why the unresolved pairs stay homogeneous, consider a pair of old parts not resolved in this stage: it contains a pair outside $R_{t+1}$. This pair agrees both with the old unresolved pairs between those parts and with the default adjacency of the two new parts containing them. The induction starts with singletons. At the end resolve the sole part with itself.

Throughout stage $t$ every path uses pairs in $R_{t+1}$, and the current partition is no finer than $\mathcal P_t$. Hence a vertex cannot reach more current parts than it could reach in $(\mathcal P_t,R_{t+1})$. The final resolution sees only one part. Neither translation increases the width at any radius, giving both inequalities between the minima.

## Radius monotonicity

If $r\le r'$ in $\mathbb N\cup\{\infty\}$, every part reachable within $r$ steps is reachable within $r'$ steps in the same state. Taking the maximum over a fixed sequence and then the minimum over sequences gives $\mathrm{mw}_r(G)\le\mathrm{mw}_{r'}(G)$.

## Depends on

- [Merge-width](../merge-width.md)
- [Construction sequences](../merge-width-model-checking/construction-sequences.md)

## Proof depends on

## Sources

- Jan Dreier and Szymon Toruńczyk, “Merge-width and First-Order Model Checking,” STOC 2025, 1944–1955, [doi:10.1145/3717823.3718259](https://doi.org/10.1145/3717823.3718259). Full version: [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), §1, Remark 1.1(2); §3.1, Lemma 3.3 and its proof. Radius monotonicity follows directly from the reachability definition preceding Definition 3.1 and the minimum in Definition 3.2.
