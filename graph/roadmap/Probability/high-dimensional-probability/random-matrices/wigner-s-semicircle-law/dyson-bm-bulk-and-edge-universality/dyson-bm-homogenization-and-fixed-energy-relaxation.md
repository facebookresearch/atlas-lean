# Homogenization of coupled Dyson Brownian motion

Along two coupled Dyson Brownian motions $\mathbf{x}(t)$ and $\mathbf{y}(t)$ started from generalized Wigner spectra, the bulk difference $N(x_i(t) - y_i(t))$ is approximated with high probability by an explicit continuum semicircular integral operator $\Psi_{t - t_0}$ applied to $\mathbf{x}(t_0) - \mathbf{y}(t_0)$.

Let $\mathbf{x}(t) = (x_1(t), \dots, x_N(t))$ and $\mathbf{y}(t) = (y_1(t), \dots, y_N(t))$ be two Ornstein–Uhlenbeck Dyson Brownian motions driven by the same standard Brownian motions and started from the spectra of two generalized Wigner matrices. For $x = 2\cos\theta$ and $y = 2\cos\phi$ in $(-2, 2)$ ($\theta, \phi \in (0, \pi)$) and $s > 0$, define the semicircular continuum homogenization kernel (Bourgade–Erdős–Yau–Yin, Lemma 3.1, equation (3.23))

$$
p_s(x, y) := \frac{1 - e^{-s}}{\bigl|e^{i(\theta + \phi)} - e^{-s/2}\bigr|^2\, \bigl|e^{i(\theta - \phi)} - e^{-s/2}\bigr|^2},
$$

and the associated linear operator

$$
(\Psi_s \mathbf{u})_i := e^{-s/2} \frac{1}{N} \sum_{j=1}^N p_s(\gamma_i, \gamma_j)\, u_j, \qquad 1 \le i \le N.
$$

Then (Bourgade–Erdős–Yau–Yin, Section 3, Theorem 3.2) there exist positive constants $\tau_0 \le 1/4$ and $\delta_1, \delta_2, \delta_3 > 0$ such that for every $t \in [2 t_0, 1]$ with $t_0 := N^{-\tau_0}/2$ and every bulk energy $E$ with $|E| < 2 - \kappa$ ($\kappa > 0$), writing $I(E, \delta_1) := \{i : |\gamma_i - E| \le N^{-1 + \delta_1}\}$ (equation (3.32), with the classical semicircle locations $\gamma_j$ of the classical-locations page, $\int_{-2}^{\gamma_j} \rho_{\mathrm{sc}}(x)\, dx = (j - \tfrac{1}{2})/N$ for $1 \le j \le N$; the page assumes these locations, while Bourgade–Erdős–Yau–Yin's equation (2.4) defines $\gamma_k$ by $\int_{-2}^{\gamma_k} \rho_{\mathrm{sc}}(x)\, dx = (k + \tfrac{1}{2})/N$ for $k = 1, \dots, N$),

$$
\mathbb{P}\!\left(\max_{i \in I(E, \delta_1)} \Bigl|N x_i(t) - N\Bigl(y_i(t) + \bigl(\Psi_{t - t_0} \mathbf{x}(t_0)\bigr)_i - \bigl(\Psi_{t - t_0} \mathbf{y}(t_0)\bigr)_i\Bigr)\Bigr| \ge N^{-\delta_2}\right) \le N^{-\delta_3}.
$$

## Depends on

- [Classical semicircle eigenvalue locations](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md)
- [Dyson Brownian motion coupling and discrete parabolic Hölder regularity](dyson-bm-coupling-and-parabolic-holder-regularity.md)

## Proof depends on

- [Optimal eigenvalue rigidity for generalized Wigner matrices](../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)
- [Dyson Brownian motion coupling and discrete parabolic Hölder regularity](dyson-bm-coupling-and-parabolic-holder-regularity.md)
- [The homogenization kernel is diagonal in the Chebyshev polynomials of the second kind](homogenization-kernel-in-the-chebyshev-basis.md)
- [The generator of the homogenization kernel](generator-of-the-homogenization-kernel.md)
- [Hydrodynamic limit of Dyson Brownian motion](../spectral-laws-and-dyson-bm/dyson-hydrodynamic-limit-and-free-convolution.md)
- [Integral kernel of the semicircle semigroup](semicircle-semigroup-integral-kernel.md)
- [Duhamel identity for discrete-to-continuum Dyson homogenization](dyson-homogenization-duhamel-identity.md)

## Expansion

Decompose the homogenization theorem into three self-contained modules following Bourgade–Erdős–Yau–Yin (2016), Section 3:

1. **Diagonalization of the continuum kernel:** Lemma 3.1, $(e^{-s K} f)(x) = \int p_s(x, y) f(y)\, \rho_{\mathrm{sc}}(y)\, dy$, via Chebyshev polynomials. For polynomials $f$ it is given by the pages on [the kernel](homogenization-kernel-in-the-chebyshev-basis.md) and on [its generator](generator-of-the-homogenization-kernel.md); the class of functions of the lemma remains to be compared.
2. **Parabolic Hölder and $L^2 \to L^\infty$ regularity:** establish the discrete parabolic oscillation estimate (Lemma 3.6) and finite-speed short-range cutoff approximation for the propagator $\mathcal{U}(s, t)$ of $\partial_t \mathbf{v} = -\mathcal{B}(t) \mathbf{v}$.
3. **Continuum homogenization comparison:** compare the discrete propagator $\mathcal{U}(t_0, t)$ against $\Psi_{t - t_0}$ by tracking macroscopic observables and Stieltjes transforms via the Helffer–Sjöstrand formula (Theorems 3.2–3.4).

For smooth functions, compare the [integral kernel of the semicircle semigroup](semicircle-semigroup-integral-kernel.md) with the polynomial formulas in item 1. The [Duhamel identity](dyson-homogenization-duhamel-identity.md) expresses the comparison error through the difference between the continuum and interpolated discrete generators. The remaining steps are to establish the discrete mean-zero smoothing estimate used to control the edge contribution, estimate the long- and short-distance parts of the Duhamel integral, and apply those bounds to the coupled Dyson trajectories to obtain the bulk probability estimate.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, Comm. Pure Appl. Math. 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624), Section 3, Lemma 3.1, equation (3.23), Theorem 3.2, and equation (3.32).
