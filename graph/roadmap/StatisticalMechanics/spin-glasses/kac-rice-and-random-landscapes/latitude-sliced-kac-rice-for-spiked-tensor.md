# Latitude-sliced Kac–Rice integral for the spiked tensor landscape

The expected critical-point and local-maximum counters of the spiked Gaussian $p$-tensor landscape reduce to a two-dimensional integral over the correlation $m$ and the objective value $x$, whose integrand is an explicit exponential factor times the expected absolute determinant of a rank-one deformed, shifted $\mathrm{GOE}$ matrix.

Let $p \ge 3$, $\lambda > 0$, and let $f(\sigma) = \lambda \langle \sigma, u\rangle^p + (2N)^{-1/2} \langle \mathbf{W}, \sigma^{\otimes p}\rangle$ on $S^{N-1}(1)$, with counters $\operatorname{Crt}_{N,\star}(M, E)$ and $\operatorname{Crt}_{N,0}(M, E)$.

**Lemma (latitude slicing).** Write $V_N(m) = \operatorname{Vol}\bigl(\partial B^{N-1}\bigl((1 - m^2)^{1/2}\bigr)\bigr)$ for the area of the latitude sphere $\{\langle \sigma, u\rangle = m\}$, $\varphi_\sigma$ for the density of the Riemannian gradient at $0$, and $H$ for the Riemannian Hessian. Then

$$
\mathbb{E}\bigl[\operatorname{Crt}_{N,\star}(M, E)\bigr] = \int_M V_N(m)\, \mathbb{E}\bigl[|\det H|\, \mathbf{1}\{f \in E\}\bigr]\, \varphi_\sigma(0)\, (1 - m^2)^{-1/2}\, dm,
$$

and the same identity with $\mathbf{1}\{H \preceq 0\}$ inserted computes $\mathbb{E}[\operatorname{Crt}_{N,0}(M, E)]$. At correlation $m$, with $Z \sim \mathcal{N}(0, 1)$, $\tilde g_{N-1} \sim \mathcal{N}(0, I_{N-1})$ and $W_{N-1} \sim \mathrm{GOE}(N-1)$ independent, the triple has the joint law

$$
f \stackrel{d}{=} \lambda m^p + \tfrac{1}{\sqrt{2N}} Z, \qquad
\operatorname{grad} f \stackrel{d}{=} p \lambda m^{p-1}\sqrt{1 - m^2}\, e_1 + \sqrt{\tfrac{p}{2N}}\, \tilde g_{N-1},
$$

$$
H \stackrel{d}{=} p(p-1)\lambda m^{p-2}(1 - m^2)\, e_1 e_1^\top + \sqrt{\tfrac{p(p-1)(N-1)}{2N}}\, W_{N-1} - p\Bigl(\lambda m^p + \tfrac{1}{\sqrt{2N}} Z\Bigr) I_{N-1},
$$

the rank-one deformed form recorded on [the conditional Hessian page](spiked-hessian-rank-one-goe-perturbation.md).

**Lemma (simplified form).** There are constants $C_N$, exponentially trivial in the sense that $N^{-1} \log C_N \to 0$, with

$$
\mathbb{E}\bigl[\operatorname{Crt}_{N,\star}(M, E)\bigr] = C_N \int_E dx \int_M (1 - m^2)^{-3/2}\, \mathbb{E}\bigl[|\det H_N|\bigr]\, e^{N \Lambda(m, x)}\, dm,
$$

$$
\Lambda(m, x) := \tfrac{1}{2}\bigl(\log(p - 1) + 1\bigr) + \tfrac{1}{2}\log(1 - m^2) - p \lambda^2 m^{2p-2}(1 - m^2) - (x - \lambda m^p)^2,
$$

and the same identity with $\mathbf{1}\{H_N \preceq 0\}$ inserted for $\operatorname{Crt}_{N,0}$, where

$$
H_N = \theta_N(m)\, e_1 e_1^\top + W_{N-1} - t_N(x)\, I_{N-1},
$$

with $W_{N-1} \sim \mathrm{GOE}(N-1)$ normalized with off-diagonal variance $1/(N-1)$ and diagonal variance $2/(N-1)$, so that its limiting spectral measure is the semicircle law on $[-2, 2]$, and

$$
t_N(x) = \Bigl(\frac{2 p N}{(p-1)(N-1)}\Bigr)^{1/2} x, \qquad \theta_N(m) = \Bigl(\frac{2 p (p-1) N}{N-1}\Bigr)^{1/2} \lambda m^{p-2}(1 - m^2).
$$

Here $\theta_N \to \theta(m)$ and $t_N \to t(x)$, the deformation amplitude and spectral shift of the conditional Hessian.

## Depends on

- [Spiked Gaussian tensor model and maximum-likelihood landscape](spiked-tensor-model-and-mle-landscape.md): the landscape $f$ and the counters $\operatorname{Crt}_{N,\star}, \operatorname{Crt}_{N,0}$
- [Kac–Rice formula for critical points on spheres](kac-rice-formula-for-critical-points-on-spheres.md): the Kac–Rice formula on $S^{N-1}(1)$
- [Spiked tensor conditional Hessian as a rank-one GOE perturbation](spiked-hessian-rank-one-goe-perturbation.md): the conditional law of $(f, \operatorname{grad} f, H)$ and the parameters $\theta(m), t(x)$

## Proof depends on

- [Kac–Rice formula for critical points on spheres](kac-rice-formula-for-critical-points-on-spheres.md): the formula applied chart by chart, then sliced by the latitude $m = \langle \sigma, u\rangle$
- [Spiked tensor conditional Hessian as a rank-one GOE perturbation](spiked-hessian-rank-one-goe-perturbation.md): the gradient density penalty and the rank-one deformed Hessian law

## Sources

- G. Ben Arous, S. Mei, A. Montanari, and M. Nica, "The Landscape of the Spiked Tensor Model", *Communications on Pure and Applied Mathematics* 72 (2019), 2282–2330, Lemma 4.2 (p. 2296) and Lemma 4.3 (p. 2297), [doi:10.1002/cpa.21861](https://doi.org/10.1002/cpa.21861).
