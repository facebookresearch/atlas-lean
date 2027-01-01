# Weak-coupling Gaussian scaling limit of the conservative stochastic Burgers equation

Let $d\ge2$ and let $\mathbb T^d$ be the torus of side $2\pi$. For $\mathbf w\in\mathbb R^d\setminus\{0\}$ and $\varepsilon>0$, with $\varepsilon<1$ when $d=2$, the regularized conservative stochastic Burgers equation of the source is

$$\partial_t\eta^\varepsilon=\tfrac12\Delta\eta^\varepsilon+\lambda_\varepsilon\,\mathbf w\cdot\Pi_{1/\varepsilon}\nabla(\Pi_{1/\varepsilon}\eta^\varepsilon)^2+(-\Delta)^{1/2}\xi,$$

with $\xi$ a [space-time white noise](../../stochastic-heat-equation-and-kpz/space-time-white-noise-and-walsh-integral.md), $\Pi_a$ the Fourier cutoff at $|k|\le a$ — the Euclidean norm in $d=2$, the sup-norm with $1/\varepsilon\in\mathbb N+\tfrac12$ in $d\ge3$ — and the coupling

$$\lambda_\varepsilon=\frac1{\sqrt{\log\varepsilon^{-2}}}\ (d=2),\qquad \lambda_\varepsilon=\varepsilon^{d/2-1}\ (d\ge3).$$

A solution is **stationary** in the source's sense when it starts from a random field with spatial white noise law $\mu$, which the equation preserves. As in the [linked equation](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md), the constant Fourier mode is taken to be $0$, in $\mu$ and in the solution; the drift and the noise do not change it.

Let $T>0$ and assume that every $\eta^\varepsilon$ is stationary in this sense, started from a field of law $\mu$ independent of the noise $\xi$. Then there is a constant $D_{\rm SHE}>0$, depending only on $d$ and $|\mathbf w|$, such that as $\varepsilon\to0$ the field $\eta^\varepsilon$ converges in law in $C([0,T],\mathcal S'(\mathbb T^d))$ to the unique stationary solution of

$$\partial_t\eta=\tfrac12\bigl(\Delta+D_{\rm SHE}(\mathbf w\cdot\nabla)^2\bigr)\eta+\bigl(-\Delta-D_{\rm SHE}(\mathbf w\cdot\nabla)^2\bigr)^{1/2}\xi,\qquad\eta(0,\cdot)=\eta_0,$$

where $\eta_0$ is a random field with law $\mu$, independent of the driving noise $\xi$, and $(\mathbf w\cdot\nabla)^2$ is the operator with Fourier multiplier $-(\mathbf w\cdot k)^2$. In dimension two the constant is explicit,

$$D_{\rm SHE}=\frac1{|\mathbf w|^2}\Bigl[\Bigl(\frac{3|\mathbf w|^2}{2\pi}+1\Bigr)^{2/3}-1\Bigr].$$

## Depends on

- [Critical 2D stochastic Burgers and anisotropic KPZ equations](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md), whose normalization on the large torus corresponds to the one above for $d=2$ after the diffusive rescaling that turns the cutoff scale into the torus size.
- [Space-time white noise and the Walsh integral](../../stochastic-heat-equation-and-kpz/space-time-white-noise-and-walsh-integral.md)

## Proof depends on

- [Diagonal replacement lemma for the iterated operator $\mathcal{A}_- (\mu - \mathcal{L}_0 G(\mu - \mathcal{L}_0))^{-1} \mathcal{A}_+$](replacement-lemma-for-2d-burgers-and-akpz-operators.md)
- The weak-coupling replacement of the iterated resolvent operators by diagonal ones and the fixed-point relation it produces for the effective multiplier; the martingale problem for the generator, with approximate solutions of its resolvent equation and the Itô trick; and the tightness that identifies the limit. This graph has no pages for those steps beyond the replacement lemma.

## Expansion

Break the proof down as for the anisotropic KPZ limit: the weak-coupling replacement lemma, the fixed-point relation giving $D_{\rm SHE}$, the approximate resolvent solutions with the Itô trick, and the tightness and identification.

## Sources

- G. Cannizzaro, M. Gubinelli and F. Toninelli, *Gaussian fluctuations for the stochastic Burgers equation in dimension $d\ge2$*, *Communications in Mathematical Physics* 405 (2024), no. 4, article 89, [DOI](https://doi.org/10.1007/s00220-024-04966-z); read in [arXiv:2304.05730v2](https://arxiv.org/abs/2304.05730) of 16 October 2023: (1.3), (1.5), (1.6), Remark 1.1, Definition 1.2, and Theorem 1.3 with (1.8) and (1.9). The published version's numbering and text were not checked.
