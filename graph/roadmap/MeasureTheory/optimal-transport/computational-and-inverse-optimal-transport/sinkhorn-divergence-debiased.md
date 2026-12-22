# Debiased Sinkhorn divergence: positivity, metrization, and interpolation

Subtracting the entropic self-transport bias defines the Sinkhorn divergence $S_\varepsilon(\mu, \nu) = \mathrm{OT}_\varepsilon(\mu, \nu) - \frac{1}{2}\mathrm{OT}_\varepsilon(\mu, \mu) - \frac{1}{2}\mathrm{OT}_\varepsilon(\nu, \nu)$, which is nonnegative, vanishes only when $\mu = \nu$, is convex in each marginal, and interpolates between OT and MMD.

**Theorem (Feydy–Séjourné–Vialard–Amari–Trouvé–Peyré, 2019).** Let $X \subset \mathbb{R}^d$ be a nonempty compact set, let $c : X \times X \to [0, \infty)$ be a continuous symmetric Lipschitz cost such that the Gibbs kernel $k_\varepsilon(x, y) := e^{-c(x, y)/\varepsilon}$ is universally positive definite on $X$ (in particular, $c(x, y) = \frac{1}{2}|x - y|^2$ or $c(x, y) = |x - y|$ for every $\varepsilon > 0$). For $\mu, \nu \in \mathcal{P}(X)$, define the **Sinkhorn divergence**

$$
S_\varepsilon(\mu, \nu) := \mathrm{OT}_\varepsilon(\mu, \nu) - \frac{1}{2}\mathrm{OT}_\varepsilon(\mu, \mu) - \frac{1}{2}\mathrm{OT}_\varepsilon(\nu, \nu).
$$

Then:

1. **Symmetry, positivity, and definiteness:** $S_\varepsilon(\mu, \nu) = S_\varepsilon(\nu, \mu) \ge 0$ for all $\mu, \nu \in \mathcal{P}(X)$, and $S_\varepsilon(\mu, \nu) = 0$ if and only if $\mu = \nu$.
2. **Convexity and metrization of weak convergence:** $S_\varepsilon(\mu, \nu)$ is convex separately in $\mu$ and in $\nu$, and $\mu_n \rightharpoonup \mu$ weakly in $\mathcal{P}(X)$ if and only if $S_\varepsilon(\mu_n, \mu) \to 0$.
3. **Asymptotic interpolation:** As $\varepsilon \to 0^+$, $S_\varepsilon(\mu, \nu) \to \mathrm{OT}_0(\mu, \nu)$; as $\varepsilon \to \infty$, $S_\varepsilon(\mu, \nu) \to \frac{1}{2}\iint (-c(x, y))\, d(\mu - \nu)(x)\, d(\mu - \nu)(y)$ (the squared energy distance / MMD associated with $-c$).

**Proof sketch.** Letting $(f_\varepsilon, g_\varepsilon)$ solve the Schrödinger system for $(\mu, \nu)$ and $(u_\varepsilon, u_\varepsilon)$ and $(v_\varepsilon, v_\varepsilon)$ solve the symmetric self-transport systems for $(\mu, \mu)$ and $(\nu, \nu)$, dual optimality yields $S_\varepsilon(\mu, \nu) \ge \frac{\varepsilon}{2} \iint e^{-c(x, y)/\varepsilon}\, d\sigma(x)\, d\sigma(y)$ for the signed measure $d\sigma = e^{u_\varepsilon/\varepsilon}\, d\mu - e^{v_\varepsilon/\varepsilon}\, d\nu$ (via Hausdorff–Young / positivity of $e^t - 1 - t$ applied to the dual objective). Strict positive definiteness of $k_\varepsilon$ forces $S_\varepsilon(\mu, \nu) \ge 0$ with equality iff $\sigma = 0$, which forces $\mu = \nu$. The limits as $\varepsilon \to 0^+$ and $\varepsilon \to \infty$ follow from zero-regularization convergence and first-order expansion of $e^{-c/\varepsilon} = 1 - c/\varepsilon + O(\varepsilon^{-2})$.

## Depends on

- [Strong duality and Schrödinger system for entropic optimal transport](entropic-ot-dual-and-schrodinger-system.md)
- [Zero-regularization convergence of entropic optimal transport](entropic-ot-vanishing-regularization-limit.md)

## Proof depends on

- [Strong duality and Schrödinger system for entropic optimal transport](entropic-ot-dual-and-schrodinger-system.md)
- [Zero-regularization convergence of entropic optimal transport](entropic-ot-vanishing-regularization-limit.md)

## Sources

- J. Feydy, T. Séjourné, F.-X. Vialard, S.-i. Amari, A. Trouvé, and G. Peyré, [*Interpolating between optimal transport and MMD using Sinkhorn divergences*](https://proceedings.mlr.press/v89/feydy19a.html), Proc. AISTATS 2019, PMLR 89 (2019), 2681–2690: Section 1.2 display (4) and Theorem 1.
- A. Ramdas, N. García Trillos, and M. Cuturi, [*On Wasserstein two-sample testing and related families of nonparametric tests*](https://doi.org/10.3390/e19020047), Entropy 19(2) (2017), 47: Section 3.3, Equation (6) (the energy-distance end, for empirical measures with the Euclidean distance).
