# Sequentially interactive local differential privacy channels and minimax risk

In sequentially interactive $\varepsilon$-local differential privacy, each of $n$ respondents applies an $\varepsilon$-private Markov channel $Q_i(\cdot \mid X_i, Z_{1:i-1})$ to their individual datum before release, defining the locally private minimax risk $\mathfrak{M}_n(\theta(\mathcal{P}), \Phi \circ \rho; \varepsilon)$.

Let $\mathcal{P}$ be a family of probability distributions on a measurable sample space $\mathcal{X}$, let $\theta : \mathcal{P} \to \Theta$ be a statistical functional into a semimetric space $(\Theta, \rho)$, and let $\Phi : [0, \infty) \to [0, \infty)$ be a nondecreasing loss function with $\Phi(0) = 0$. Given $n \ge 1$ i.i.d. observations $X_1, \dots, X_n \sim P \in \mathcal{P}$ and a privacy parameter $\varepsilon > 0$, a **sequentially interactive $\varepsilon$-locally differentially private (LDP) channel** $Q \in \mathcal{Q}_\varepsilon$ is a sequence of conditional Markov kernels $Q_i(\cdot \mid x_i, z_1, \dots, z_{i-1})$ into measurable spaces $\mathcal{Z}_i$ ($i = 1, \dots, n$) such that for every $i$, every history $z_{1:i-1}$, every measurable $S \subseteq \mathcal{Z}_i$, and every pair $x, x' \in \mathcal{X}$,

$$
Q_i(S \mid x, z_{1:i-1}) \le e^{\varepsilon}\, Q_i(S \mid x', z_{1:i-1}).
$$

A channel is **non-interactive** ($Q \in \mathcal{Q}_{\varepsilon, \mathrm{ni}}$) if $Q_i(\cdot \mid x_i, z_{1:i-1}) = Q_i(\cdot \mid x_i)$ does not depend on earlier transcripts. Writing $M^n_Q(P)$ for the induced marginal law of the private transcript $Z_{1:n} = (Z_1, \dots, Z_n)$ under $X_{1:n} \sim P^n$, the **locally differentially private minimax risk** is

$$
\mathfrak{M}_n\bigl(\theta(\mathcal{P}), \Phi \circ \rho; \varepsilon\bigr) = \inf_{Q \in \mathcal{Q}_\varepsilon} \inf_{\hat{\theta}} \sup_{P \in \mathcal{P}} \mathbb{E}_{P, Q}\!\left[\Phi\bigl(\rho(\hat{\theta}(Z_{1:n}), \theta(P))\bigr)\right],
$$

where the inner infimum ranges over all measurable estimators $\hat{\theta} : \mathcal{Z}_1 \times \dots \times \mathcal{Z}_n \to \Theta$ (and restricting $Q$ to $\mathcal{Q}_{\varepsilon, \mathrm{ni}}$ defines the non-interactive locally private minimax risk $\mathfrak{M}_n^{\mathrm{ni}}$). By contrast, the **central $(\varepsilon, \delta)$-DP minimax risk** takes the infimum over joint mechanisms $M : \mathcal{X}^n \to \mathcal{M}_1(\Theta)$ satisfying $(\varepsilon, \delta)$-differential privacy with respect to single-record Hamming adjacency on $\mathcal{X}^n$.

## Depends on

- [Differential privacy](../../../../ComputerScience/cryptography/differential-privacy/differentially-private.md)

## Proof depends on

- [Differential privacy](../../../../ComputerScience/cryptography/differential-privacy/differentially-private.md)

## Sources

- J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Minimax optimal procedures for locally private estimation*, Journal of the American Statistical Association 113 (2018), 182–201, [DOI:10.1080/01621459.2017.1389735](https://doi.org/10.1080/01621459.2017.1389735), Section 2.1–2.3 (Definitions 1 and 2).
- T. T. Cai, Y. Wang, and L. Zhang, *The cost of privacy: Optimal rates of convergence for parameter estimation with differential privacy*, Annals of Statistics 49 (2021), 2825–2850, [DOI:10.1214/21-AOS2058](https://doi.org/10.1214/21-AOS2058) ([arXiv:1902.04495v5](https://arxiv.org/abs/1902.04495v5)), Section 1 (Definition 1) and Section 2.1 (Eq. (2.1)).
