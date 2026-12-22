# CD-NOD Phase II: causal direction identification from distribution shifts

Regime shifts $C$ break Markov equivalence even in linear Gaussian models: an edge between changing and invariant modules is oriented via its triple with $C$ (a $v$-structure when the invariant node is the cause, a non-collider when it is the effect), and independent module changes separate forward from anti-causal conditionals.

Let $(X, C)$ satisfy the assumptions of [CD-NOD Phase I: non-stationary mechanism detection and skeleton recovery](cd-nod-skeleton-and-change-detection.md) on $\mathcal{G}^{\mathrm{aug}} = (V \cup \{C\}, E^{\mathrm{aug}})$, and let $X_i - X_j$ be an adjacent pair in $G$.

1. **Orientation via invariance ($(C \to X_i) \in E^{\mathrm{aug}}$ and $(C \to X_j) \notin E^{\mathrm{aug}}$).** Suppose $X_i$ has a changing causal module while $X_j$ has an invariant causal module. Because $C$ is exogenous, the induced triple $(C, X_i, X_j)$ is oriented uniquely as:
   - $X_i \to X_j$ if $C \perp X_j \mid (X_i, S)$ for some subset $S \subseteq V \setminus \{i, j\}$ (no $v$-structure at $X_i$);
   - $X_j \to X_i$ if $C \not\perp X_j \mid (X_i, S)$ for every $S \subseteq V \setminus \{i, j\}$ while $C \perp X_j \mid S'$ for some $S' \subseteq V \setminus \{i, j\}$ (collider $C \to X_i \leftarrow X_j$).

2. **Orientation when both mechanisms change independently ($(C \to X_i) \in E^{\mathrm{aug}}$ and $(C \to X_j) \in E^{\mathrm{aug}}$).** Consider the bivariate pair $X_i \to X_j$ where both $P(X_i \mid C)$ and $P(X_j \mid X_i, C)$ vary across regimes $C$ with independent mechanism changes (and non-degenerate variation in $P(X_i \mid C)$ and non-constant dependence of $X_j$ on $X_i$). Then the forward conditional-law pair $(P(X_i \mid C),\, P(X_j \mid X_i, C))$ is independent across $C$, whereas in the anti-causal direction $(P(X_j \mid C),\, P(X_i \mid X_j, C))$ is generically dependent across $C$ (Huang et al. 2020, Section 4.2, and Section 4.3, Assumption 3 and Theorem 2, condition (2)).

## Depends on

- [CD-NOD Phase I: non-stationary mechanism detection and skeleton recovery](cd-nod-skeleton-and-change-detection.md)
- [Independent causal changes across non-stationary regimes](independent-causal-mechanisms-and-distribution-shift.md)

## Proof depends on

- [CD-NOD Phase I: non-stationary mechanism detection and skeleton recovery](cd-nod-skeleton-and-change-detection.md)
- [Independent causal changes across non-stationary regimes](independent-causal-mechanisms-and-distribution-shift.md)

## Sources

- B. Huang, K. Zhang, J. Zhang, J. Ramsey, R. Sanchez-Romero, C. Glymour, and B. Schölkopf, *Causal discovery from heterogeneous/nonstationary data*, Journal of Machine Learning Research 21 (2020), 1–53, [JMLR](https://jmlr.org/papers/v21/19-232.html), Section 3.2 and Section 4 (Theorem 1 and Theorem 2).
