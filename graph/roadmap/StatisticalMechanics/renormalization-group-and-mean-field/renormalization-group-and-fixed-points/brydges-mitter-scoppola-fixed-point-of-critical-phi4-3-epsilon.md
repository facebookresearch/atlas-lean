# Non-Gaussian fixed point of the critical $(\phi^4)_{3,\varepsilon}$ model

Brydges, Mitter and Scoppola prove that, for a $\phi^4$ perturbation of a scalar Gaussian field in $\mathbb{R}^3$ with the fractional covariance $(-\Delta)^{-(3+\varepsilon)/4}$, the renormalization-group iterations have a non-Gaussian fixed point with one unstable direction when $\varepsilon > 0$ is small.

Let $0 \le \varepsilon < 1$, and let $\phi$ be the mean-zero Gaussian random distribution on $\mathbb{R}^3$ with covariance $(-\Delta)^{-(3+\varepsilon)/4}$, whose kernel satisfies the following Fourier identity in the sense of distributions:

$$
C(x-y) = \int_{\mathbb{R}^3} \frac{d^3 p}{(2\pi)^3}\, e^{i p \cdot (x - y)}\, (|p|^2)^{-(3+\varepsilon)/4},
$$

Off the diagonal $x\ne y$, this kernel is a constant multiple of $|x - y|^{-(3-\varepsilon)/2}$. For $\varepsilon = 1$ this is the covariance of the massless scalar field in $\mathbb{R}^3$. For $0 \le \varepsilon < 1$ the covariance is Osterwalder–Schrader positive and pointwise positive off the diagonal, and it is the Green's function of a stable Lévy process in $\mathbb{R}^3$ with index $(3 + \varepsilon)/2$. The Euclidean $(\phi^4)_{3,\varepsilon}$ model perturbs this Gaussian measure by a $\phi^4$ interaction, which is marginal for $\varepsilon = 0$.

**Theorem (Brydges–Mitter–Scoppola, 2003).** Consider the infinite-volume critical theory with a fixed ultraviolet cutoff at the unit length scale. For $\varepsilon > 0$ sufficiently small, the renormalization-group iterations have a non-Gaussian fixed point with one unstable direction. The stable critical manifold near this fixed point exists, and under the renormalization-group iterations the critical theories converge to the fixed point.

The theorem concerns this single-component model with fractional covariance, not the short-range $O(N)$ model of the one-loop pages beside it.

## Depends on

- [Linearized RG operator, scaling dimensions, and Widom scaling](linearized-rg-and-scaling-dimensions.md): unstable directions and the stable manifold of a fixed point.

## Proof depends on

The proof is a rigorous multiscale analysis of the renormalization-group map; its prerequisites are to be recorded by the expansion.

## Expansion

Expand into: (1) the paper's ultraviolet cutoff of the covariance, its decomposition into fluctuation covariances of finite range, and the canonical dimensions $[\phi] = (3 - \varepsilon)/4$, $[g] = \varepsilon$ and $[\mu] = (3 + \varepsilon)/2$ of the field and of the couplings $g$ of $:\phi^4:$ and $\mu$ of $:\phi^2:$ (§1.1, eqs. (1.5)–(1.7)); (2) the renormalization-group map on the coupling constants and the remainder, and its approximate fixed point $\bar g = O(\varepsilon)$ (§5, eq. (5.4)); (3) the estimates that make the map contract near that point in the stable directions (§5, Theorem 1), and the construction of the critical manifold (§6). The section and equation numbers are those of the arXiv version; check each step against the published paper.

## Sources

- D. C. Brydges, P. K. Mitter and B. Scoppola, [*Critical $(\Phi^4)_{3,\varepsilon}$*](https://doi.org/10.1007/s00220-003-0895-4), *Communications in Mathematical Physics* 240 (2003), 281–327, abstract (the model, the positivity of the covariance and the theorem as stated above).
- D. C. Brydges, P. K. Mitter and B. Scoppola, [*Critical $(\Phi^4)_{3,\varepsilon}$*](https://arxiv.org/abs/hep-th/0206040v2), arXiv:hep-th/0206040v2 (6 June 2002), §1.1, eqs. (1.1)–(1.7) (the covariance $(-\Delta)^{-(3+\varepsilon)/4}$, its Lévy-process interpretation and the canonical dimensions), §5 and §6.
