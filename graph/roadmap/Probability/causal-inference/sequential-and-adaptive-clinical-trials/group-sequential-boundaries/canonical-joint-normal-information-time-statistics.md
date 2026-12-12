# Canonical joint-normal information-time test statistics

In asymptotic group-sequential trial theory, standardized interim test statistics evaluated at increasing Fisher information fractions share a universal multivariate normal independent-increments structure equivalent to a rescaled Brownian motion with drift.

**Definition.** Fix $K \ge 1$ interim analyses with Fisher information levels $0 < \mathcal{I}_1 < \dots < \mathcal{I}_K \le \mathcal{I}_{\max}$, information fractions $t_k = \mathcal{I}_k / \mathcal{I}_{\max} \in (0, 1]$, and treatment-effect parameter $\theta \in \mathbb{R}$. A random vector $(Z_1, \dots, Z_K) \in \mathbb{R}^K$ obeys the **canonical group-sequential joint normal distribution** with drift $\eta = \theta \sqrt{\mathcal{I}_{\max}}$ if $(Z_1, \dots, Z_K)$ is jointly Gaussian with

$$\mathbb{E}[Z_k] = \theta\sqrt{\mathcal{I}_k} = \eta\sqrt{t_k}, \qquad \operatorname{Cov}(Z_j, Z_k) = \sqrt{\frac{\mathcal{I}_j}{\mathcal{I}_k}} = \sqrt{\frac{t_j}{t_k}} \qquad (1 \le j \le k \le K).$$

Equivalently, the **Brownian-scale (B-value) process** $B(t_k) := \sqrt{t_k}\,Z_k$ has independent Gaussian increments with $\mathbb{E}[B(t_k)] = \eta t_k$ and $\operatorname{Cov}(B(t_j), B(t_k)) = t_j$ for $j \le k$.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Jennison and B. W. Turnbull, *Group Sequential Methods with Applications to Clinical Trials*, Chapman & Hall/CRC (2000), Chapter 3 (canonical joint distribution of sequentially computed test statistics), <https://doi.org/10.1201/9780367805326>.
- K. K. G. Lan and D. M. Zucker, "Sequential monitoring of clinical trials: the role of information and Brownian motion", *Statistics in Medicine* 12(8) (1993), 753–765, <https://doi.org/10.1002/sim.4780120804>.
