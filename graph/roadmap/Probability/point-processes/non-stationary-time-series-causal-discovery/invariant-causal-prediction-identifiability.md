# Invariant Causal Prediction (ICP) parent-set identifiability and coverage

Across heterogeneous environments $e \in \mathcal{E}$ that do not directly intervene on a target variable $Y$, intersecting all predictor subsets $S$ yielding an invariant conditional law $P^e(Y \mid X_S)$ identifies a sound subset of the true causal parents $\mathrm{PA}(Y)$ with finite-sample coverage control.

Let $Y$ be a real-valued target variable and $X = (X_1, \dots, X_p)$ a vector of $p \ge 1$ predictor variables observed across a finite collection of environments (regimes) $e \in \mathcal{E}$. Assume **structural invariance of the target mechanism**: there exists a subset $S^* = \mathrm{PA}_G(Y) \subseteq \{1, \dots, p\}$ (the true causal parents of $Y$) and a fixed conditional distribution $P^*(Y \mid X_{S^*})$ such that for every environment $e \in \mathcal{E}$,

$$
P^e\bigl(Y \mid X_{S^*}^e = x\bigr) = P^*(Y \mid x) \qquad \text{for } P^e\text{-almost every } x
$$

(in the linear additive-noise setting, $Y^e = \mu + \gamma^{*\top} X^e + \varepsilon^e$ with $\operatorname{supp}(\gamma^*) = S^*$, $\varepsilon^e \perp X_{S^*}^e$, and $\varepsilon^e \stackrel{d}{=} F_\varepsilon$ invariant across all $e \in \mathcal{E}$).

1. **Population soundness (Eq. 6 and Theorem 2).** Call a subset $S \subseteq \{1, \dots, p\}$ *plausible* if the invariance hypothesis $H_{0, S}$ (that $P^e(Y \mid X_S^e)$ is identical across all $e \in \mathcal{E}$) holds. Because $S^*$ itself satisfies $H_{0, S^*}$, the **identifiable causal parent set**

$$
S(\mathcal{E}) = \bigcap_{S \subseteq \{1, \dots, p\} :\, H_{0, S} \text{ holds}} S
$$

satisfies $S(\mathcal{E}) \subseteq S^* = \mathrm{PA}_G(Y)$ with no false causal discoveries. Moreover, in a linear Gaussian structural equation model where $\mathcal{E}$ contains the observational environment $e = 1$ and, for each $k \in \{1, \dots, p\}$, an environment $e$ intervening on $X_k$ alone, the interventions being either all do-interventions $\mathrm{do}(X_k = a_k^e)$ with $a_k^e \ne \mathbb{E}(X_k^1)$ or all noise interventions $\varepsilon_k^e \stackrel{d}{=} A_k^e \varepsilon_k^1$ with $1 \ne \mathbb{E}(A_k^e)^2 < \infty$, exact identification $S(\mathcal{E}) = S^*$ holds (Theorem 2).

2. **Finite-sample coverage guarantee (Theorem 1).** Given valid level-$\alpha$ tests $\phi_S \in \{0, 1\}$ for each hypothesis $H_{0, S}$ ($\mathbb{P}_{H_{0, S}}(\phi_S = 1) \le \alpha$ for $\alpha \in (0, 1)$), the empirical estimator $\widehat{S}_n = \bigcap_{S : \phi_S = 0} S$ (with the empty intersection taken as $\emptyset$) satisfies

$$
\mathbb{P}\bigl(\widehat{S}_n \subseteq S^*\bigr) \ge 1 - \alpha.
$$

## Depends on

- [Non-stationary and heterogeneous-domain structural causal model](non-stationary-scm-with-domain-index.md)
- [Population least-squares characterization](../../linear-models-multivariate/ordinary-least-squares/is-min-on-population-least-squares-iff.md)

## Proof depends on

- [Non-stationary and heterogeneous-domain structural causal model](non-stationary-scm-with-domain-index.md)

## Sources

- J. Peters, P. Bühlmann, and N. Meinshausen, *Causal inference by using invariant prediction: identification and confidence intervals*, Journal of the Royal Statistical Society Series B 78 (2016), 947–1012, [DOI:10.1111/rssb.12167](https://doi.org/10.1111/rssb.12167) ([arXiv:1501.01332](https://arxiv.org/abs/1501.01332)), Section 2 (Eq. 6 and Theorem 1) and Section 4.3 (Theorem 2).
