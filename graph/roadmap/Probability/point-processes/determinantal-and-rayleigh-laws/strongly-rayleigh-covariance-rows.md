# Covariance row sums of strongly Rayleigh laws

Let $X = (X_1, \dots, X_n)$ be a random vector with values in $\{0,1\}^n$ whose law is [strongly Rayleigh](binary-law-generating-models.md), that is, whose generating polynomial $\mathbb{E} \prod_{i : X_i = 1} z_i$ is real stable. Then every row of the covariance matrix of $X$ has a nonnegative sum:

$$
\sum_{j=1}^{n} \operatorname{Cov}(X_i, X_j) \ge 0 \qquad (1 \le i \le n).
$$

Let $(X_i)_{i \ge 1}$ be a sequence of $\{0,1\}$-valued random variables such that $(X_1, \dots, X_n)$ is strongly Rayleigh for every $n \ge 1$. Then, for every $i \ge 1$, $\sum_{j=1}^{\infty} \operatorname{Cov}(X_i, X_j) \ge 0$ and

$$
\sum_{j=1}^{\infty} \bigl\lvert \operatorname{Cov}(X_i, X_j) \bigr\rvert \le 2 \operatorname{Var}(X_i) \le \frac{1}{2} .
$$

Both statements cover every index $i$, including a coordinate that is almost surely constant.

## Depends on

- [Strongly Rayleigh generating polynomials and determinantal cylinder laws](binary-law-generating-models.md)

## Proof depends on

- [Conditional covering for finite strongly Rayleigh laws](strongly-rayleigh-conditional-covering.md)
- [Negative dependence and Poisson-binomial counts under strongly Rayleigh measures](../../../ComputerScience/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/strongly-rayleigh-negative-dependence.md)

## Remarks

**The source's claims beyond the statement above.** OpenAI's preprint "The free uniform spanning forest is a factor of IID" (September 25, 2026) credits "The covariance-row estimate below" to Alishahi, Barzegar and Zamani and to Ghosh, Liggett and Pemantle (§6, p. 15), and states:

> **Lemma 6.1** (Strongly Rayleigh response). Let $F$ be a nonempty finite set and let $\mu$ be a strongly Rayleigh probability law on $\{0,1\}^F$. For $h \in \mathbb{R}^F$, let
>
> $$\mu_h(x) = \frac{\exp(\sum_{j \in F} h_j x_j)\mu(x)}{\sum_{z \in \{0,1\}^F} \exp(\sum_{j \in F} h_j z_j)\mu(z)}, \qquad p_i(h) = \mathbb{E}_{\mu_h} X_i.$$
>
> For every $i, j \in F$, the derivative identity below holds, and for every $i \in F$ the row satisfies
>
> $$\frac{\partial p_i}{\partial h_j} = \operatorname{Cov}_{\mu_h}(X_i, X_j), \qquad \sum_{j \in F} \left| \frac{\partial p_i}{\partial h_j} \right| \le 2 p_i(h)(1 - p_i(h)) \le \frac{1}{2}. \qquad (6.1)$$
>
> Consequently
>
> $$|p_i(h) - p_i(h')| \le \frac{1}{2} \max_{j \in F} |h_j - h'_j| \qquad (h, h' \in \mathbb{R}^F). \qquad (6.2)$$

(§6, Lemma 6.1, p. 16.) The source is an unrefereed preprint. The derivative identity in (6.1) is stated for every law on $\{0,1\}^F$ on [Covariance derivative of a finite exponential tilt](finite-external-field-response.md), and the tilted law $\mu_h$ is strongly Rayleigh by [Positive external fields preserve the strongly Rayleigh property](strongly-rayleigh-external-field.md).

[Claimed statement: `StronglyRayleighDPP.lean`, lines 132–146](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/StronglyRayleighDPP.lean#L132-L146), `OAI.Problem336AdditiveD139.finite_strongly_rayleigh_response`, with its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/StronglyRayleighDPP.json) and the [scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/231.md).

## Sources

- K. Alishahi, M. Barzegar and M. Zamani, "On tail triviality of negatively dependent stochastic processes", *Ann. Probab.* 51(4) (2023), 1548–1558, <https://doi.org/10.1214/23-AOP1626>; read in arXiv:2203.03935v2: §2.2, Lemma 2.5 (the nonnegative row sums of a strongly Rayleigh vector, which the authors credit to Ghosh, Liggett and Pemantle) and inequality (1), p. 4, stated there for strongly Rayleigh sequences $(X_i)_{i \in \mathbb{N}}$, those for which $(X_1, \dots, X_n)$ is strongly Rayleigh for every $n$.
- S. Ghosh, T. M. Liggett and R. Pemantle, "Multivariate CLT follows from strong Rayleigh property", in *2017 Proceedings of the Fourteenth Workshop on Analytic Algorithmics and Combinatorics (ANALCO)*, SIAM (2017), 139–147, <https://doi.org/10.1137/1.9781611974775.14>; read in arXiv:1607.03036v1: Lemma 3.2, p. 7, that the covariance matrix of a random integer vector with real stable generating function has nonnegative row and column sums.
- OpenAI, "The free uniform spanning forest is a factor of IID", September 25, 2026, §6, Lemma 6.1, pp. 15–16, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026.pdf>, for the Remarks. The source is an unrefereed preprint.
