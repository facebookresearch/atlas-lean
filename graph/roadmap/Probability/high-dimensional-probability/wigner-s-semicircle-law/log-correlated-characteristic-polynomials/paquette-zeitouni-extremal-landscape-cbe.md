# Paquette–Zeitouni convergence in law of the CUE and CbetaE maximum

For every circular $\beta$-ensemble ($\beta > 0$), including Haar-unitary CUE ($\beta = 2$), the centered maximum $\max_{\theta \in [0, 2\pi]} \log|\det(I - e^{-i\theta} U_N)| - \sqrt{\frac{2}{\beta}}\bigl(\log N - \frac{3}{4}\log\log N\bigr)$ converges in distribution to a randomly shifted Gumbel law governed by the OPUC derivative martingale limit $\mathcal{B}_\infty(\beta)$.

Fix $\beta > 0$ and let $U_N$ have eigenvalues distributed according to the circular $\beta$-ensemble $\mathrm{C}\beta\mathrm{E}_N$ ($N \ge 3$). Define the centered maximum

$$
\widetilde{M}_{N,\beta}^{\mathrm{circ}} := \max_{\theta \in [0, 2\pi]} \log\bigl|\det(I - e^{-i\theta} U_N)\bigr| - \sqrt{\frac{2}{\beta}}\left(\log N - \frac{3}{4}\log\log N\right).
$$

Then as $N \to \infty$:

1. **Distributional convergence of the maximum:** $\widetilde{M}_{N,\beta}^{\mathrm{circ}}$ converges in distribution to a nondegenerate random variable $X_{\infty,\beta} = C_\beta + G_\beta + \frac{1}{\sqrt{2\beta}} \log \mathcal{B}_\infty(\beta)$, where $C_\beta \in \mathbb{R}$ is a deterministic constant, $G_\beta$ is an independent Gumbel random variable with $\mathbb{P}(G_\beta \le x) = \exp(-e^{-\sqrt{2\beta}\, x})$, and $\mathcal{B}_\infty(\beta) \in (0, \infty)$ is the total mass of the limiting random Radon measure $\mathcal{M}_\infty^{(\beta)}$ on $S^1$ constructed as the derivative martingale limit of the orthogonal-polynomial (OPUC) Prüfer recursion (Paquette–Zeitouni, Theorem 1.1 and Theorem 1.6). Equivalently,

    $$
    \mathbb{P}\bigl(X_{\infty,\beta} \le x\bigr) = \mathbb{E}\!\left[\exp\Bigl(-e^{\sqrt{2\beta}\, C_\beta}\, \mathcal{B}_\infty(\beta)\, e^{-\sqrt{2\beta}\, x}\Bigr)\right], \qquad x \in \mathbb{R}.
    $$

2. **Sequential decorated Poisson approximation of the extremal landscape:** More generally, for every fixed window parameter $k_1$, the extremal point process of local near-maxima and their local shapes is approximated sequentially (in the $\partial_2$ metric as $N \to \infty$ followed by the window parameters $k_1, k_2 \to \infty$) by a decorated Poisson point process whose spatial intensity is governed by the OPUC derivative martingale measure $\mathcal{M}_\infty^{(\beta)}$ and whose local shape decorations are given by coupled diffusions related to the complex stochastic sine equation (Paquette–Zeitouni, Theorems 1.10–1.11; convergence of the local decorations themselves as $k_1 \to \infty$ is left open, and Remark 1.2 notes that it is anticipated, though not proved there, that the law of $\frac{1}{\sqrt{2\beta}}\log \mathcal{B}_\infty(\beta)$ is itself Gumbel).

## Depends on

- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)
- [Fyodorov–Hiary–Keating maximum conjecture for characteristic polynomials](fyodorov-hiary-keating-maximum-conjecture.md)

## Proof depends on

- [Tightness of the centered maximum of the CUE and circular beta-ensemble characteristic polynomial](cue-and-cbe-characteristic-polynomial-maximum-tightness.md)
- [Bramson–Aïdékon convergence of the branching random walk extremum](bramson-aidekon-maximum-of-branching-random-walk.md)

## Expansion

Decompose the Paquette–Zeitouni extremal-landscape proof into four stages following *Forum Math. Sigma* 13 (2025):

1. **Coarse-to-fine scale splitting via Prüfer phases:** split $\log \Phi_N^*(e^{i\theta})$ into a macroscopic/mesoscopic field (up to scale $L$) and a microscopic residual field coupled to independent copies of the $\mathrm{Sine}_\beta$ transfer-matrix diffusion on disjoint arcs.
2. **Convergence of the OPUC derivative martingale:** show that the exponentiated coarse OPUC field weighted by the barrier defect converges weakly to the nondegenerate random Radon measure $\mathcal{M}_\infty^{(\beta)}(d\theta)$ on $S^1$ with total mass $\mathcal{B}_\infty(\beta)$.
3. **Microscopic tail asymptotics and decoration law:** prove that conditioned on the coarse field, each mesoscopic arc produces a local maximum exceeding the threshold with probability asymptotic to $c_\beta e^{-\sqrt{2\beta}\, x}$ times its local derivative-martingale weight, together with a universal local shape decoration.
4. **Sequential Poissonization of separated peaks:** verify conditional asymptotic independence across separated mesoscopic arcs given the coarse scales to establish the sequential decorated Poisson approximation in the $\partial_2$ metric (Theorems 1.10–1.11) and deduce the shifted Gumbel CDF (Theorem 1.1).

## Sources

- E. Paquette and O. Zeitouni, *The extremal landscape for the $\mathrm{C}\beta\mathrm{E}$ ensemble*, Forum Math. Sigma 13 (2025), e1, 1–126, [DOI](https://doi.org/10.1017/fms.2024.129), Section 1, Theorem 1.1, Remark 1.2, Theorem 1.6, and Theorems 1.10–1.11.
