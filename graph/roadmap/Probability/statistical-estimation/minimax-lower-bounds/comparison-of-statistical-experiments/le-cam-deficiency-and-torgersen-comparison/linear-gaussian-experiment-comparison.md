# Comparison of linear Gaussian experiments

A linear Gaussian experiment $\mathcal{E}_1 = \{N(A_1 \theta, \Sigma_1) : \theta \in \mathbb{R}^p\}$ is at least as informative as $\mathcal{E}_2 = \{N(A_2 \theta, \Sigma_2) : \theta \in \mathbb{R}^p\}$ (with $\Sigma_1, \Sigma_2 \succ 0$) if and only if their Fisher information matrices satisfy the Loewner inequality $A_1^\top \Sigma_1^{-1} A_1 \succeq A_2^\top \Sigma_2^{-1} A_2$.

Let $p, n_1, n_2 \ge 1$, let $A_1 \in \mathbb{R}^{n_1 \times p}$ and $A_2 \in \mathbb{R}^{n_2 \times p}$ be real matrices, and let $\Sigma_1 \in \mathbb{R}^{n_1 \times n_1}$ and $\Sigma_2 \in \mathbb{R}^{n_2 \times n_2}$ be symmetric positive definite matrices. Define the two linear Gaussian experiments with common parameter space $\Theta = \mathbb{R}^p$:

$$
\mathcal{E}_1 = \bigl(\mathbb{R}^{n_1}, \mathcal{B}(\mathbb{R}^{n_1}), \{N(A_1 \theta, \Sigma_1) : \theta \in \mathbb{R}^p\}\bigr), \qquad \mathcal{E}_2 = \bigl(\mathbb{R}^{n_2}, \mathcal{B}(\mathbb{R}^{n_2}), \{N(A_2 \theta, \Sigma_2) : \theta \in \mathbb{R}^p\}\bigr),
$$

with Fisher information matrices $M_1 = A_1^\top \Sigma_1^{-1} A_1$ and $M_2 = A_2^\top \Sigma_2^{-1} A_2$ in $\mathbb{R}^{p \times p}$. Then $\mathcal{E}_1 \succeq \mathcal{E}_2$ (equivalently $\delta(\mathcal{E}_1, \mathcal{E}_2) = 0$) if and only if $M_1 - M_2$ is positive semidefinite:

$$
v^\top A_1^\top \Sigma_1^{-1} A_1 v \ge v^\top A_2^\top \Sigma_2^{-1} A_2 v \qquad \text{for every } v \in \mathbb{R}^p.
$$

Moreover, when $M_1 \succeq M_2$, the randomization is realized explicitly by the affine Gaussian Markov kernel $K(x, \cdot) = N(Cx, \Sigma_2 - C \Sigma_1 C^\top)$ with $C = A_2 M_1^+ A_1^\top \Sigma_1^{-1}$, where $M_1^+$ is the Moore–Penrose pseudoinverse of $M_1$.

## Proof sketch

*Sufficiency ($M_1 \succeq M_2 \implies \mathcal{E}_1 \succeq \mathcal{E}_2$):* Since $\Sigma_i \succ 0$, $\ker(M_i) = \ker(A_i)$, and $M_1 \succeq M_2 \succeq 0$ implies $\ker(M_1) \subseteq \ker(M_2) = \ker(A_2)$. Hence $A_2(I_p - M_1^+ M_1) = 0$, so $C A_1 = A_2 M_1^+ M_1 = A_2$. Furthermore $C \Sigma_1 C^\top = A_2 M_1^+ M_1 M_1^+ A_2^\top = A_2 M_1^+ A_2^\top$. Setting $B = \Sigma_2^{-1/2} A_2$, we have $B^\top B = M_2 \preceq M_1$, so $\|B M_1^{+/2}\|_2 \le 1$, which implies $B M_1^+ B^\top \preceq I_{n_2}$ and thus $\Omega = \Sigma_2 - C \Sigma_1 C^\top \succeq 0$. For $X \sim N(A_1 \theta, \Sigma_1)$ and independent $Z \sim N(0, \Omega)$, the vector $Y = C X + Z$ has law $N(C A_1 \theta, C \Sigma_1 C^\top + \Omega) = N(A_2 \theta, \Sigma_2)$ for every $\theta \in \mathbb{R}^p$.

*Necessity ($\mathcal{E}_1 \succeq \mathcal{E}_2 \implies M_1 \succeq M_2$):* Fix any $v \in \mathbb{R}^p$ and restrict both experiments to the dichotomy $\Theta_v = \{0, v\}$. In $\mathcal{E}_i$, the log-likelihood ratio between $\theta = v$ and $\theta = 0$ is sufficient and transforms the dichotomy to $\{N(0, 1), N(\sqrt{v^\top M_i v}, 1)\}$, whose total-variation distance is $2\Phi(\frac{1}{2}\sqrt{v^\top M_i v}) - 1$. By data processing for total variation under $\mathcal{E}_1 \succeq \mathcal{E}_2$ and strict monotonicity of $\Phi$, we obtain $v^\top M_1 v \ge v^\top M_2 v$ for all $v \in \mathbb{R}^p$.

## Depends on

- [Blackwell informativeness preorder](../blackwell-sherman-stein-randomization/blackwell-informativeness-preorder.md)
- [One-sided Le Cam deficiency](le-cam-deficiency.md)
- [The additive-noise kernel](../../../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/noise-kernel.md)

## Proof depends on

- [Blackwell informativeness preorder](../blackwell-sherman-stein-randomization/blackwell-informativeness-preorder.md)
- [One-sided Le Cam deficiency](le-cam-deficiency.md)
- [The additive-noise kernel](../../../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/noise-kernel.md)
- [Data-processing inequality for total variation](../../../../../InformationTheory/information-inequalities/strong-data-processing-and-dobrushin-s-coefficie/total-variation-dist-comp-le-self.md)
- [Cdf gaussian Real eq std](../../../../distributions/continuous/gaussian-and-log-normal-laws/continuity-of-the-gaussian-cdf/cdf-gaussian-real-eq-std.md)

## Sources

- O. H. Hansen and E. N. Torgersen, "Comparison of linear normal experiments", *Annals of Statistics* 2(2) (1974), 367–373, Theorem 1, [DOI:10.1214/aos/1176342670](https://doi.org/10.1214/aos/1176342670).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Theorem 7.5.1, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Theorem 70.2, [DOI:10.1515/9783110850826](https://doi.org/10.1515/9783110850826).
