# Spiked tensor conditional Hessian as a rank-one GOE perturbation

At overlap $m = \langle \sigma, u\rangle$ and objective value $x = f(\sigma)$ in the spiked Gaussian $p$-tensor landscape, the conditional Riemannian Hessian is a shifted $\mathrm{GOE}^{N-1}$ matrix perturbed by a rank-one spike along the tangent direction toward $u$.

Let $N \ge 2$, $p \ge 3$, $\lambda \ge 0$, and consider the spiked tensor landscape $f(\sigma) = \lambda \langle \sigma, u\rangle^p + (2N)^{-1/2} \langle \mathbf{W}, \sigma^{\otimes p}\rangle$ on $S^{N-1}(1)$. Fix $\sigma \in S^{N-1}(1)$ with correlation $m = \langle \sigma, u\rangle \in (-1, 1)$, and choose an orthonormal basis $(e_1, \dots, e_{N-1})$ of $T_\sigma S^{N-1}(1)$ with $e_1 := (u - m \sigma) / \sqrt{1 - m^2}$ pointing along the projected signal direction. Let $W_{N-1} \sim \mathrm{GOE}(N - 1)$ be normalized with limiting semicircle support $[-2, 2]$ (off-diagonal variance $1 / (N - 1)$ and diagonal variance $2 / (N - 1)$).

**Lemma (Ben Arous–Mei–Montanari–Nica, 2019, §5).** Conditionally on $\nabla_{\mathbb{S}} f(\sigma) = 0$ and $f(\sigma) = x$:

1. (Gradient density penalty.) The Riemannian gradient of the deterministic signal is $\nabla_{\mathbb{S}} (\lambda \langle \sigma, u\rangle^p) = \lambda p m^{p-1} \sqrt{1 - m^2}\, e_1$, while the noise gradient is $\mathcal{N}(0, \frac{p}{2N} I_{N-1})$, independent of the noise value and projected ambient Hessian. Hence the gradient density at $0$ carries the exact Gaussian penalty

$$
p_{\nabla_{\mathbb{S}} f(\sigma)}(0) = \left(\frac{\pi p}{N}\right)^{\!-(N - 1)/2} \exp\Bigl(-N\, p\, \lambda^2 m^{2p - 2}(1 - m^2)\Bigr).
$$

2. (Rank-one deformed GOE Hessian.) In the basis $(e_1, \dots, e_{N-1})$, the conditional Riemannian Hessian $\nabla_{\mathbb{S}}^2 f(\sigma)$ has the exact law

$$
\nabla_{\mathbb{S}}^2 f(\sigma) \;\stackrel{d}{=}\; \sqrt{\frac{p(p - 1)(N - 1)}{2 N}}\, \Bigl(W_{N - 1} + \theta(m)\, e_1 e_1^\top - t(x)\, I_{N - 1}\Bigr)
$$

(up to the factor $\sqrt{(N-1)/N} = 1 + O(N^{-1})$ in $\theta, t$), with exact rank-one deformation amplitude and spectral shift

$$
\theta(m) := \sqrt{2 p(p - 1)}\, \lambda m^{p - 2}(1 - m^2),
\qquad
t(x) := \sqrt{\frac{2 p}{p - 1}}\, x.
$$

3. (Spiked-GOE negative-definiteness rate.) The probability that $\nabla_{\mathbb{S}}^2 f(\sigma) \preceq 0$ (i.e. $\lambda_{\max}(W_{N-1} + \theta(m) e_1 e_1^\top) \le t(x)$) is governed at speed $N$ by Maïda's large deviation rate function $L(\theta, t)$:

$$
L(\theta, t) = \begin{cases}
\infty, & t < 2, \\[4pt]
\dfrac{1}{4}\displaystyle\int_{\theta + 1/\theta}^{t} \sqrt{y^2 - 4}\, dy - \dfrac{\theta}{2}\Bigl(t - \theta - \dfrac{1}{\theta}\Bigr) + \dfrac{1}{8}\Bigl(t^2 - \bigl(\theta + \dfrac{1}{\theta}\bigr)^2\Bigr), & \theta > 1 \text{ and } 2 \le t < \theta + \dfrac{1}{\theta}, \\[8pt]
0, & \text{otherwise}.
\end{cases}
$$

## Depends on

- [Spiked Gaussian tensor model and maximum-likelihood landscape](spiked-tensor-model-and-mle-landscape.md): spiked Gaussian $p$-tensor landscape $f(\sigma)$
- [Riemannian gradient and Hessian on the sphere](riemannian-gradient-and-hessian-on-the-sphere.md): Riemannian gradient and Hessian projection formulas on $S^{N-1}(1)$
- [Conditional shifted-GOE Hessian law of the pure spherical p-spin model](conditional-hessian-law-of-pure-spherical-p-spin.md): pure $p$-spin conditional GOE Hessian structure

## Proof depends on

- [Riemannian gradient and Hessian on the sphere](riemannian-gradient-and-hessian-on-the-sphere.md): projection $P_\sigma (u u^\top) P_\sigma = (1 - m^2) e_1 e_1^\top$ and Euler shift $-p x I_{N-1}$
- [Conditional shifted-GOE Hessian law of the pure spherical p-spin model](conditional-hessian-law-of-pure-spherical-p-spin.md): independence of noise gradient from noise value and ambient Hessian
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md): rank-one deformed GOE eigenvalue density via the Harish-Chandra–Itzykson–Zuber spherical integral

## Sources

- G. Ben Arous, S. Mei, A. Montanari, and M. Nica, "The Landscape of the Spiked Tensor Model", *Communications on Pure and Applied Mathematics* 72 (2019), 2282–2330, §2 and §5, [doi:10.1002/cpa.21861](https://doi.org/10.1002/cpa.21861).
- M. Maïda, "Large deviations for the largest eigenvalue of rank one deformations of Gaussian ensembles", *Electronic Journal of Probability* 12 (2007), 1131–1150, Theorem 2.1, [doi:10.1214/EJP.v12-438](https://doi.org/10.1214/EJP.v12-438).
