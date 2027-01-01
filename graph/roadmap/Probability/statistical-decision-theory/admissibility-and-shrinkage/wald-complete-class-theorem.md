# Wald's complete class theorem

In a statistical decision problem with finitely many states and with the closed upper risk set below, every admissible decision rule is a Bayes rule for some prior, so the Bayes rules form a complete class and admissibility questions reduce to Bayesian ones.

**Theorem (Wald's complete class theorem, finite parameter space).** Let $\Theta = \{\theta_1, \dots, \theta_k\}$ be finite and nonempty, let $\mathcal{D}$ be the convex set of randomized decision rules of a statistical decision problem with loss $L : \Theta \times \mathcal{A} \to [0, \infty)$, and let the risk set

$$
\mathcal{S} = \bigl\{ (R(\theta_1, \delta), \dots, R(\theta_k, \delta)) : \delta \in \mathcal{D} \bigr\} \subseteq \mathbb{R}^k
$$

be nonempty and bounded below coordinatewise, with $\mathcal{S} + [0, \infty)^k$ closed (closed from below). Rules with the same risk vector are identified. Then: (i) every admissible rule $\delta$ is Bayes with respect to some prior $\pi = (\pi_1, \dots, \pi_k)$ on $\Theta$, that is, $\sum_j \pi_j R(\theta_j, \delta) = \inf_{\delta'} \sum_j \pi_j R(\theta_j, \delta')$; (ii) every rule $\delta$ is weakly dominated by an admissible rule $\delta^\ast$ ($R(\theta_j, \delta^\ast) \le R(\theta_j, \delta)$ for all $j$), so the admissible rules form a minimal complete class; (iii) if all $\pi_j > 0$, every Bayes rule with respect to $\pi$ is admissible.

## Expansion

The node needs convexity of $\mathcal{S}$ (randomization mixes risk points) and the closedness of the upper image $\mathcal{S} + [0,\infty)^k$, which guarantees that for each $s \in \mathcal{S}$ the compact set $(s - [0,\infty)^k) \cap (\mathcal{S} + [0,\infty)^k)$ contains a minimal point of $\mathcal{S}$; this gives (ii) (a one-state risk set like $(0, 1]$ violates the closedness and has no admissible rule). For (i), the convex set $\mathcal{S}$ and the open orthant $s - (0,\infty)^k$ at an admissible point $s$ are disjoint, so the supporting hyperplane theorem gives a nonzero normal with nonnegative coordinates, which after normalization is a prior making $s$ Bayes. Part (iii) is the elementary argument that a strictly positive prior has no dominated Bayes rule.

## Depends on

- [Finite unequal-cost binary risk](../../bayesian-statistics/decision-theory/finite-binary-risk-eq-avg-risk.md)

## Proof depends on

- [Finite unequal-cost binary risk](../../bayesian-statistics/decision-theory/finite-binary-risk-eq-avg-risk.md)

## Sources

- A. Wald, "An essentially complete class of admissible decision functions", *The Annals of Mathematical Statistics*, 1947, Theorems 1 and 2, <https://doi.org/10.1214/aoms/1177730345>.
