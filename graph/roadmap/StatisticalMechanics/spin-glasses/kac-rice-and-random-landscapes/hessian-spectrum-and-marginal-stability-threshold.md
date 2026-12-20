# Hessian bulk spectrum and marginal stability at the threshold energy

At a typical critical point of the pure spherical $p$-spin model with intensive energy $u$, the empirical spectral distribution of the normalized Riemannian Hessian converges to a shifted semicircle law whose lower edge touches zero precisely at the threshold energy $u = -E_\infty(p)$.

Let $p \ge 3$ be an integer, and let $H_{N, p}$ be the pure spherical $p$-spin Hamiltonian on $S^{N-1}(\sqrt{N})$. For a critical point $\sigma \in S^{N-1}(\sqrt{N})$ at intensive energy $u = N^{-1} H_{N, p}(\sigma)$, let $\mu_{\sigma} := \frac{1}{N-1} \sum_{j = 1}^{N - 1} \delta_{\nu_j(\sigma)}$ denote the empirical spectral measure of the Riemannian Hessian $\nabla_{\mathbb{S}}^2 H_{N, p}(\sigma)$.

**Theorem (Shifted semicircle Hessian law and marginal stability; Auffinger–Ben Arous–Černý, 2013; Subag, 2017).**

1. (Limiting shifted semicircle bulk spectrum.) Under the conditional Kac–Rice law at intensive energy $u \in \mathbb{R}$, the empirical spectral measure $\mu_\sigma$ of $\nabla_{\mathbb{S}}^2 H_{N, p}(\sigma)$ converges weakly in probability (exponentially fast at speed $N^2$) to the shifted Wigner semicircle law $\rho_{\mathrm{sc}}^{(p, u)}$ with density

$$
\rho_{\mathrm{sc}}^{(p, u)}(t) = \frac{1}{2 \pi p(p - 1)} \sqrt{\Bigl(4 p(p - 1) - (t + p u)^2\Bigr)_+},
\qquad
\operatorname{supp}\bigl(\rho_{\mathrm{sc}}^{(p, u)}\bigr) = \Bigl[-p u - 2\sqrt{p(p - 1)},\; -p u + 2\sqrt{p(p - 1)}\Bigr].
$$

2. (Spectral edge and marginal stability at $u = -E_\infty(p)$.) Writing $E_\infty(p) = 2\sqrt{(p-1)/p}$, the lower bulk spectral edge of $\rho_{\mathrm{sc}}^{(p, u)}$ is

$$
\lambda_{\mathrm{edge}}^{-}(u) := -p u - 2\sqrt{p(p - 1)} = p\bigl(-u - E_\infty(p)\bigr).
$$

Consequently:
   - (*Gapped local minima*, $u < -E_\infty(p)$): $\lambda_{\mathrm{edge}}^{-}(u) > 0$, so typical critical points in $[-E_0(p), -E_\infty(p))$ have a strictly positive spectral gap separating their Hessian bulk from zero (gapped local minima and finite-index saddles with $O(1)$ outlier negative eigenvalues);
   - (*Marginal stability threshold*, $u = -E_\infty(p)$): $\lambda_{\mathrm{edge}}^{-}(-E_\infty(p)) = 0$, so the semicircle bulk touches zero with a square-root pseudogap $\rho_{\mathrm{sc}}^{(p, -E_\infty)}(t) \propto \sqrt{t}$ as $t \downarrow 0$ (abundant near-zero curvature modes);
   - (*Extensive-index saddles*, $u > -E_\infty(p)$): $\lambda_{\mathrm{edge}}^{-}(u) < 0$, so a strictly positive fraction of the $(N-1)$ Hessian eigenvalues are negative and local minima are super-exponentially rare ($O(e^{-c N^2})$).

## Depends on

- [Conditional shifted-GOE Hessian law of the pure spherical p-spin model](conditional-hessian-law-of-pure-spherical-p-spin.md): shifted-GOE conditional law of $\nabla_{\mathbb{S}}^2 H_{N,p}(\sigma)$ at energy $N u$
- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](auffinger-ben-arous-cerny-annealed-complexity.md): threshold energy $-E_\infty(p) = -2\sqrt{(p-1)/p}$ and complexity dichotomy
- [Wigner's semicircle law](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/wigner-semicircle.md): Wigner's semicircle law for GOE bulk spectra

## Proof depends on

- [Conditional shifted-GOE Hessian law of the pure spherical p-spin model](conditional-hessian-law-of-pure-spherical-p-spin.md): exact scaling $\sqrt{2 p(p-1)} M_{N-1} - p u I_{N-1}$ with $M_{N-1}$ supported on $[-\sqrt{2}, \sqrt{2}]$
- [Wigner's semicircle law](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/wigner-semicircle.md): convergence of the GOE empirical spectral measure to the semicircle law
- [Bai–Yin theorem](../../../Probability/high-dimensional-probability/random-matrices/operator-norm-of-random-matrices/tendsto-wigner-op-norm-div-sqrt.md): edge convergence of the extreme eigenvalues of GOE to $\pm \sqrt{2}$
- [Ben Arous–Guionnet large deviation principle](../../../Probability/large-deviations/ben-arous-guionnet-large-deviations/ben-arous-guionnet-ldp.md): speed-$N^2$ large deviation control of the empirical spectral measure around the shifted semicircle

## Sources

- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, §2.2 and Theorem 2.15, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422).
- E. Subag, "The geometry of the Gibbs measure of pure spherical spin glasses", *Inventiones Mathematicae* 210 (2017), 135–209, §1–2, [doi:10.1007/s00222-017-0726-4](https://doi.org/10.1007/s00222-017-0726-4).
