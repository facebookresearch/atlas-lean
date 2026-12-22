# Parabolic Schauder estimates in Besov–Hölder spaces

The heat semigroup $P_t = e^{t\Delta}$ gains $2\theta$ derivatives in Besov–Hölder spaces at cost $t^{-\theta}$, and the Duhamel integral $\mathcal{I}(g)(t) = \int_0^t P_{t - s} g(s)\,ds$ gains two full spatial derivatives (and one time derivative) uniformly on $[0, T]$.

Let $M = \mathbb{T}^d$ or $\mathbb{R}^d$, let $P_t := e^{t\Delta}$ ($t > 0$) be the heat semigroup on $M$, and for $T > 0$, $\gamma \ge 0$, and $\alpha \in \mathbb{R}$, let $\mathcal{M}^\gamma_T \mathcal{C}^\alpha$ be the time-weighted space with norm $\|f\|_{\mathcal{M}^\gamma_T \mathcal{C}^\alpha} := \sup_{t \in (0, T]} t^\gamma \|f(t)\|_{\mathcal{C}^\alpha}$ (writing $C_T \mathcal{C}^\alpha$ when $\gamma = 0$), and let $C^{\nu}_T \mathcal{C}^\beta$ denote the time-Hölder seminorm $\sup_{0 \le s < t \le T} |t - s|^{-\nu} \|f(t) - f(s)\|_{\mathcal{C}^\beta}$ for $\nu \in (0, 1]$.

**Theorem (Parabolic Schauder estimates).**

1. *(Heat semigroup smoothing.)* For every $\alpha \in \mathbb{R}$ and $\theta \ge 0$, $\|P_t f\|_{\mathcal{C}^{\alpha + 2\theta}} \lesssim t^{-\theta} \|f\|_{\mathcal{C}^\alpha}$ uniformly for $t \in (0, T]$; moreover, for every $\nu \in [0, 1]$, $\|(P_t - I) f\|_{\mathcal{C}^{\alpha - 2\nu}} \lesssim t^\nu \|f\|_{\mathcal{C}^\alpha}$.
2. *(Duhamel spatial gain.)* Let $\alpha \in \mathbb{R}$, $\gamma \in [0, 1)$, and $\varepsilon \in (0, 2)$. For the Duhamel integral $\mathcal{I}(g)(t) := \int_0^t P_{t - s} g(s)\,ds$:

$$
\|\mathcal{I}(g)\|_{\mathcal{M}^\gamma_T \mathcal{C}^{\alpha + 2}} \lesssim \|g\|_{\mathcal{M}^\gamma_T \mathcal{C}^\alpha} \qquad (\gamma = 0 \text{ or } \gamma \in (0, 1)),
$$

and for $T \le 1$, $\|\mathcal{I}(g)\|_{C_T \mathcal{C}^{\alpha + 2 - \varepsilon}} \lesssim T^{\varepsilon/2} \|g\|_{C_T \mathcal{C}^\alpha}$ (yielding a small contraction factor $T^{\varepsilon/2}$ for short-time fixed-point arguments).
3. *(Time–space Hölder gain.)* For every $\beta \in [\alpha, \alpha + 2)$ with $\nu := (\alpha + 2 - \beta)/2 \in (0, 1]$, $\|\mathcal{I}(g)\|_{C^\nu_T \mathcal{C}^\beta} \lesssim \|g\|_{C_T \mathcal{C}^\alpha}$.

## Depends on

- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p, q}$](littlewood-paley-decomposition-and-besov-spaces.md)
- [Fundamental solution of the heat equation](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/heat-kernel.md)

## Proof depends on

- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p, q}$](littlewood-paley-decomposition-and-besov-spaces.md)
- [Fundamental solution of the heat equation](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/heat-kernel.md)

## Sources

- M. Gubinelli, P. Imkeller, and N. Perkowski, *Paracontrolled distributions and singular PDEs*, Forum Math. Pi 3 (2015), e6, Appendix A, Lemmas A.7–A.9, [Cambridge](https://doi.org/10.1017/fmp.2015.2).
- H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential Equations*, Springer (2011), Chapter 2, Lemma 2.4 and Section 3.4, [Springer](https://doi.org/10.1007/978-3-642-16830-7).
