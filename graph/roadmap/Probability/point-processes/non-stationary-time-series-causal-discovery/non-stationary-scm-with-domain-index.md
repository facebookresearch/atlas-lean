# Non-stationary and heterogeneous-domain structural causal model

A non-stationary or heterogeneous-domain structural causal model introduces an observed time-regime or domain index $C$ driving changing causal modules and possible shared pseudo-confounders $g^l(C)$, embedding distribution shifts into an augmented DAG $\mathcal{G}^{\mathrm{aug}}$.

Let $V = \{1, \dots, d\}$ ($d \ge 2$) index observed random variables $X = (X_1, \dots, X_d)$ governed by a fixed directed acyclic graph $G = (V, E)$, and let $C$ be an observed exogenous surrogate variable representing the time index (in non-stationary time series) or domain index (in multi-environment data). Following Huang et al. (2020), a **non-stationary / heterogeneous-domain structural causal model** is specified by

$$
X_i = f_i\bigl(\mathrm{PA}_G(X_i),\, \mathbf{g}_i(C),\, \theta_i(C),\, \varepsilon_i\bigr), \qquad i \in V,
$$

where:

1. $\varepsilon_1, \dots, \varepsilon_d$ are mutually independent exogenous disturbances; each $\varepsilon_i$ is independent of $C$ and of $\mathrm{PA}_G(X_i)$ and has non-zero variance (the model is not deterministic);
2. $\mathbf{g}_i(C) \subseteq \{g^1(C), \dots, g^L(C)\}$ is a subset of smooth or discrete functions of $C$ representing **pseudo-confounders** (latent factors whose values are determined by the time/domain index $C$, possibly shared across multiple variables $X_i$ so that conditioning on $C$ restores causal sufficiency across $V$);
3. $\theta_i(C)$ denotes the effective parameters of $P(X_i \mid \mathrm{PA}_G(X_i), C)$, which are functions of $C$; each $\theta_i(C)$ is specific to $X_i$ and independent of $\theta_j(C)$ for $j \ne i$;
4. the **augmented causal DAG** $\mathcal{G}^{\mathrm{aug}} = (V \cup \{C\}, E^{\mathrm{aug}})$ adds directed edges $C \to X_i$ for precisely those vertices $i \in V$ whose causal module $P(X_i \mid \mathrm{PA}_G(X_i), C)$ varies with $C$, and contains no edge pointing into $C$ (the page uses the simplified augmented graph over $V \cup \{C\}$; Huang et al., Section 3.1, Assumption 2, include explicit $g^l(C)$ and $\theta_i(C)$ nodes).

Because $C$ is exogenous and captures all shared regime drivers, the conditional distribution given $C$ factorizes as

$$
P(X_1, \dots, X_d \mid C) = \prod_{i=1}^d P\bigl(X_i \mid \mathrm{PA}_G(X_i), C\bigr).
$$

## Depends on

- [Regular conditional distribution](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)
- [Independence of sigma-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [d-separation via moralization of ancestral graphs](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-moralization-criterion-for-d-separation/d-separated-iff-separated-by-moral-graph.md)

## Proof depends on

- [d-separation via moralization of ancestral graphs](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-moralization-criterion-for-d-separation/d-separated-iff-separated-by-moral-graph.md)

## Sources

- B. Huang, K. Zhang, J. Zhang, J. Ramsey, R. Sanchez-Romero, C. Glymour, and B. Schölkopf, *Causal discovery from heterogeneous/nonstationary data*, Journal of Machine Learning Research 21 (2020), 1–53, [JMLR](https://jmlr.org/papers/v21/19-232.html), Section 2 and Section 3.1 (Eq. 2).
