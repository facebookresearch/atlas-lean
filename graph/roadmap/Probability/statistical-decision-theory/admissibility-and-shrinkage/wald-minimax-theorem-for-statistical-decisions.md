# Wald's minimax theorem for statistical decision problems

A statistical decision problem with finitely many states is a zero-sum game against nature; under convexity and closedness the minimax risk equals the largest Bayes risk, attained by a least favourable prior against which a minimax rule is Bayes.

**Theorem (Wald's minimax theorem, finite parameter space).** Let $\Theta = \{\theta_1, \dots, \theta_k\}$ be finite and nonempty, let $\mathcal{D}$ be the convex set of randomized decision rules, and let the risk set

$$
\mathcal{S} = \bigl\{ (R(\theta_1, \delta), \dots, R(\theta_k, \delta)) : \delta \in \mathcal{D} \bigr\} \subseteq \mathbb{R}^k
$$

be nonempty and bounded below coordinatewise, with $\mathcal{S} + [0, \infty)^k$ closed (closed from below). For a prior $\pi$ in the probability simplex $\Delta_k$ write $r(\pi, \delta) = \sum_j \pi_j R(\theta_j, \delta)$. Then

$$
\min_{\delta \in \mathcal{D}} \max_{1 \le j \le k} R(\theta_j, \delta) \ = \ \max_{\pi \in \Delta_k} \inf_{\delta \in \mathcal{D}} r(\pi, \delta),
$$

both extrema being attained: a minimax rule $\delta^\ast$ and a least favourable prior $\pi^\ast$ exist, and $\delta^\ast$ is Bayes with respect to $\pi^\ast$.

## Expansion

Let $v = \inf_\delta \max_j R(\theta_j, \delta)$. Closedness of $\mathcal{S} + [0, \infty)^k$ and boundedness below give a rule attaining $v$ (the set $\{s \in \mathcal{S} + [0,\infty)^k : \max_j s_j \le v + 1\}$ is compact). The convex sets $\mathcal{S}$ and $Q_v = \{s : \max_j s_j < v\}$ are disjoint, so a separating hyperplane has a normal with nonnegative coordinates; normalized, it is a prior $\pi^\ast$ with $\inf_\delta r(\pi^\ast, \delta) \ge v$, while $r(\pi, \delta) \le \max_j R(\theta_j, \delta)$ gives the reverse inequality. This is a special case of the von Neumann minimax theorem for the bilinear payoff on the simplex.

## Depends on

- [Von Neumann's minimax theorem](../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/matrix-game-minimax.md)
- [Finite unequal-cost binary risk](../../bayesian-statistics/decision-theory/finite-binary-risk-eq-avg-risk.md)

## Proof depends on

- [Von Neumann's minimax theorem](../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/matrix-game-minimax.md)
- [Finite unequal-cost binary risk](../../bayesian-statistics/decision-theory/finite-binary-risk-eq-avg-risk.md)

## Sources

- A. Wald, "Statistical decision functions", *The Annals of Mathematical Statistics*, 1949, Section 4, <https://doi.org/10.1214/aoms/1177730030>.
