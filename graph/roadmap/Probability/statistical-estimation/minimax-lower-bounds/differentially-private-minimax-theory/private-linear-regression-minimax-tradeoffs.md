# Privacy–accuracy–sample-size minimax trade-offs for linear regression and logistic models

Under central $(\varepsilon, \delta)$-DP ($0 < \varepsilon \le 1$, $0 \le \delta < \delta_0$, $n\delta\sqrt{\log(1/\delta)} \le c_0\sigma\sqrt{d}$), Gaussian linear regression has minimax risk $\Omega(\min\{1, \sigma^2(d/n + d^2/(n^2\varepsilon^2))\})$ (matched up to logs under (D), (P) by split-sample noisy GD); local $\varepsilon$-DP logistic regression has risk $\ge \min(d/4, d^2/(4n(e^{\varepsilon}-1)^2))$.

Let $d \ge 1$, $n \ge 1$, and consider i.i.d. observations $D = \{(y_i, \mathbf{x}_i)\}_{i=1}^n$.

1. **Central $(\varepsilon, \delta)$-DP Gaussian linear regression (Cai, Wang, and Zhang, arXiv:1902.04495v6, Theorems 4.1–4.2).** Consider $y_i = \mathbf{x}_i^\top \beta + \xi_i$ with $\xi_i \sim \mathcal{N}(0, \sigma^2)$ independent of $\mathbf{x}_i$ and design covariance $\Sigma_x = \mathbb{E}[\mathbf{x} \mathbf{x}^\top]$. Let $\mathcal{M}_{\varepsilon, \delta}$ denote the class of $(\varepsilon, \delta)$-differentially private estimators, adjacent data sets being those that differ by one individual datum.
   - **Lower bound (Theorem 4.1):** Over the class $\mathcal{P}(\sigma, d, \Theta)$ of these models with $\Theta = \{\beta \in \mathbb{R}^d : \|\beta\|_2 \le 1\}$, there are positive universal constants $c_0$ and $\delta_0$ such that, if $0 < \varepsilon \le 1$, $0 \le \delta < \delta_0$, and $n \delta \sqrt{\log(1/\delta)} \le c_0 \sigma \sqrt{d}$ (with $\delta \sqrt{\log(1/\delta)}$ read as $0$ at $\delta = 0$), then

$$
\inf_{M \in \mathcal{M}_{\varepsilon, \delta}} \sup_{P \in \mathcal{P}(\sigma, d, \Theta)} \mathbb{E}_P\bigl[\|M(y, X) - \beta(P)\|_{\Sigma_x}^2\bigr] \gtrsim \min\left\{1,\ \sigma^2 \left(\frac{d}{n} + \frac{d^2}{n^2 \varepsilon^2}\right)\right\}.
$$

   For fixed $\sigma > 0$ the condition $n \delta \sqrt{\log(1/\delta)} \le c_0 \sigma \sqrt{d}$ follows from $\delta < n^{-(1+\omega)}$ for all sufficiently large $n$; the cap by $1$ reflects the diameter of $\Theta$.

   - **Upper bound (Algorithm 4.1, Lemma 4.2, and Theorem 4.2):** Let $0 < \varepsilon \le 1$ and $0 < \delta < 1/2$. Algorithm 4.1 clips every design vector to the Euclidean ball of radius $B_2$, $\bar{\mathbf{x}}_i = \mathbf{x}_i \min\{1, B_2/\|\mathbf{x}_i\|_2\}$ (with $\bar{\mathbf{x}}_i = 0$ if $\mathbf{x}_i = 0$), partitions the observations, independently of the data, into disjoint blocks $I_0, \dots, I_{T-1}$ of size $b = \lfloor n/T \rfloor$ (discarding at most $T - 1$ observations), and iterates $\beta^{t+1} = \Pi_C\bigl(\beta^t - (\eta^0/b) \sum_{i \in I_t} \Pi_R(\bar{\mathbf{x}}_i^\top \beta^t - y_i)\, \bar{\mathbf{x}}_i + \mathbf{w}_t\bigr)$ with independent $\mathbf{w}_t \sim \mathcal{N}_d\bigl(0, 32 (\eta^0)^2 R^2 B_2^2 \log(1.25/\delta)/(b^2 \varepsilon^2) \, I_d\bigr)$, where $\Pi_R$ clips a scalar to $[-R, R]$ and $\Pi_C$ is the Euclidean projection onto $\{\mathbf{u} : \|\mathbf{u}\|_2 \le C\}$. For every $B_2, R, C > 0$ it is $(\varepsilon, \delta)$-DP for every input distribution. Assume (D) $\mathbb{E}\mathbf{x} = 0$, $\sup_{\|u\|_2 = 1} \|u^\top \mathbf{x}\|_{\psi_2} \le K_x$ and $L^{-1} I_d \preceq \Sigma_x \preceq L I_d$, and (P) $\|\beta\|_2 \le c_\beta$ and $C \ge c_\beta$ (the source writes $c_0$ for $c_\beta$), and let $0 < \eta < 1/4$. There are constants $C_1, C_2, C_3, C_4$, and an implicit constant in the bound below, depending only on $L$ and $K_x$, such that, with $\eta^0 = 1/(4L)$, $T = \lceil C_1 L^2 \log(en) \rceil$, $B_2 = C_2 K_x \sqrt{d + \log(8n/\eta)}$, $R = C_3 (\sigma + K_x C) \sqrt{\log(8nT/\eta)}$ and $\beta^0 = 0$, if $b \ge C_4 \{d + \log(8T/\eta)\}$, then with probability at least $1 - \eta$

$$
\|\beta^T - \beta\|_2^2 \lesssim \frac{\sigma^2 \{d + \log(8T/\eta)\}}{b} + \frac{B_2^2 R^2 \{d + \log(8T/\eta)\} \log(1/\delta)}{b^2 \varepsilon^2} + \frac{1}{n}.
$$

2. **Local $\varepsilon$-DP logistic regression minimax rate (Duchi, Jordan, and Wainwright 2018, Section 5.2.1, Corollary 6).** Under sequentially interactive $\varepsilon$-LDP for the logistic family $\mathcal{P}$ of distributions on $(X, Y) \in \{-1, 1\}^d \times \{-1, 1\}$ with $P(Y = y \mid X = x) = (1 + e^{-y \theta^\top x})^{-1}$ and $\|\theta\|_2^2 \le d$, the minimax squared $\ell_2$ risk obeys, for every $\varepsilon > 0$,

$$
\mathfrak{M}_n\bigl(\theta(\mathcal{P}),\, \|\cdot\|_2^2 \wedge d;\, \varepsilon\bigr) \ge \min\!\left(\frac{d}{4},\; \frac{d^2}{4 n (e^{\varepsilon} - 1)^2}\right).
$$

For $\varepsilon \in (0, 1]$, this scales as $\Omega(\min(d, d^2 / (n \varepsilon^2)))$.

## Depends on

- [Locally differentially private Assouad minimax lower bound](private-assouad-minimax-lower-bound.md)
- [Central differential privacy minimax risk for low-dimensional mean estimation](central-dp-score-attack-and-minimax-mean-bounds.md)
- [Population least-squares characterization](../../../linear-models-multivariate/ordinary-least-squares/is-min-on-population-least-squares-iff.md)
- [Private stochastic convex optimization has the non-private rate in the common regime](../../../../ComputerScience/cryptography/privacy-accounting-lower-bounds-and-private-learning/private-convex-optimization-and-noisy-sgd/dp-sco-optimal-rate.md)

## Proof depends on

- [Locally differentially private Assouad minimax lower bound](private-assouad-minimax-lower-bound.md)
- [Central differential privacy minimax risk for low-dimensional mean estimation](central-dp-score-attack-and-minimax-mean-bounds.md)
- [Private stochastic convex optimization has the non-private rate in the common regime](../../../../ComputerScience/cryptography/privacy-accounting-lower-bounds-and-private-learning/private-convex-optimization-and-noisy-sgd/dp-sco-optimal-rate.md)

## Expansion

A good expansion states the four intermediate results as their credited sources state them, with locators:

1. **Regression tracing-attack lower bound (Cai, Wang, and Zhang, arXiv:1902.04495v6, Section 4.1, Lemma 4.1 and Theorem 4.1):** the tracing-score properties and the capped minimax lower bound under $0 < \varepsilon \le 1$, $0 \le \delta < \delta_0$, and $n \delta \sqrt{\log(1/\delta)} \le c_0 \sigma \sqrt{d}$.
2. **Split-sample noisy gradient descent upper bound (Section 4.2, Algorithm 4.1, Lemma 4.2, and Theorem 4.2):** the distribution-free $(\varepsilon, \delta)$-DP calibration and the high-probability convergence bound under (D) and (P).
3. **Locally private logistic regression lower bound (Duchi, Jordan, and Wainwright 2018, Section 5.2.1, Corollary 6):** the hypercube application of Proposition 3 to the logistic family on $\{-1, 1\}^d \times \{-1, 1\}$.
4. **Locally private SGD attainment (Section 5.2.1, Lemma 2):** unbiased $\ell_2$-ball privatization of individual gradients combined with Polyak–Juditsky averaged SGD.

## Sources

- T. T. Cai, Y. Wang, and L. Zhang, *The cost of privacy: Rates of convergence for parameter estimation with differential privacy*, arXiv:1902.04495v6 (18 September 2026), [arXiv:1902.04495v6](https://arxiv.org/abs/1902.04495v6), Section 4.1 (Lemma 4.1, Theorem 4.1) and Section 4.2 (Algorithm 4.1, Lemma 4.2, Theorem 4.2); revised version of *The cost of privacy: Optimal rates of convergence for parameter estimation with differential privacy*, Annals of Statistics 49 (2021), 2825–2850, [DOI:10.1214/21-AOS2058](https://doi.org/10.1214/21-AOS2058), which states earlier forms of these theorems.
- J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Minimax optimal procedures for locally private estimation*, Journal of the American Statistical Association 113 (2018), 182–201, [DOI:10.1080/01621459.2017.1389735](https://doi.org/10.1080/01621459.2017.1389735), Section 5.2.1, Lemma 2 and Corollary 6.
