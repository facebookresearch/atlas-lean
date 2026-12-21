# Kantorovich–Rubinstein $W_1$ misfit for signed waveforms in full-waveform inversion

Extending $1$-Wasserstein duality to signed oscillatory signals via the bounded-Lipschitz Kantorovich–Rubinstein norm removes the nonnegativity and mass-conservation requirements of $W_2^2$ in seismic full-waveform inversion while yielding an explicit adjoint source for gradient-based inversion.

**Theorem (Métivier–Brossier–Mérigot–Oudet–Virieux, 2016).** Let $\Omega \subset \mathbb{R}^d$ be a nonempty compact subset equipped with the $\ell^1$ distance $d(x, y) = \sum_{k=1}^d |x_k - y_k|$ and Lebesgue measure $dx$ (representing the receiver-time domain of seismic traces) and fix a bound $M > 0$. Define the bounded $1$-Lipschitz dual ball

$$
\operatorname{BL}_1^M(\Omega) := \bigl\{ \varphi \in C(\Omega) : |\varphi(x) - \varphi(y)| \le d(x, y) \text{ for all } x, y \in \Omega,\ \|\varphi\|_\infty \le M \bigr\}.
$$

For any two signed integrable signals $f, g \in L^1(\Omega)$ (not required to be nonnegative or to have equal total integral), define the **Kantorovich–Rubinstein misfit functional**

$$
\mathcal{J}_{\mathrm{KR}, M}(f, g) := \sup_{\varphi \in \operatorname{BL}_1^M(\Omega)} \int_\Omega \varphi(x)\bigl(f(x) - g(x)\bigr)\, dx.
$$

1. **Norm property:** $\mathcal{J}_{\mathrm{KR}, M}(f, g) = \|f - g\|_{\mathrm{KR}, M}$ defines a norm on $L^1(\Omega)$.
2. **Adjoint source subgradient:** For any $f, g \in L^1(\Omega)$, the supremum is attained by at least one maximizing potential $\varphi^* \in \operatorname{BL}_1^M(\Omega)$ (by Arzelà–Ascoli), and every such maximizer $\varphi^*$ belongs to the convex subdifferential $\partial_f \mathcal{J}_{\mathrm{KR}, M}(f, g)$, providing the adjoint source in full-waveform inversion gradient computation.

**Proof.** $\operatorname{BL}_1^M(\Omega)$ is symmetric, convex, and compact in $C(\Omega)$ by Arzelà–Ascoli, so the linear functional $\varphi \mapsto \int \varphi (f - g)\, dx$ attains its supremum at some $\varphi^* \in \operatorname{BL}_1^M(\Omega)$, yielding a norm on $L^1(\Omega)$ (since $\operatorname{BL}_1^M(\Omega)$ spans a dense subspace of $C(\Omega)$) and the subgradient characterization $\mathcal{J}_{\mathrm{KR}, M}(f', g) - \mathcal{J}_{\mathrm{KR}, M}(f, g) \ge \int \varphi^*(f' - f)\, dx$.

## Depends on

- [Subdifferential of a convex function](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Proof depends on

- [Subdifferential of a convex function](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Sources

- L. Métivier, R. Brossier, Q. Mérigot, E. Oudet, and J. Virieux, [*Measuring the misfit between seismograms using an optimal transport distance: application to full waveform inversion*](https://doi.org/10.1093/gji/ggw014), Geophys. J. Int. 205(1) (2016), 345–377: Section 2.1.
- L. Métivier, R. Brossier, Q. Mérigot, E. Oudet, and J. Virieux, [*An optimal transport approach for seismic tomography: application to 3D full waveform inversion*](https://doi.org/10.1088/0266-5611/32/11/115008), Inverse Problems 32(11) (2016), 115008: Section 2, eq. (23), and Section 4, eqs. (69)–(71).
