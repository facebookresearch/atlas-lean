# Convexity of squared $W_2$ distance under shifts, dilations, and partial amplitude loss for FWI

Unlike the oscillatory $L^2$ waveform misfit (which suffers from cycle skipping in full-waveform inversion), the squared $2$-Wasserstein distance between a probability density and its translated, dilated, or partially amplitude-rescaled perturbation is convex in each deformation parameter.

**Theorem (Engquist–Froese–Yang, 2016; Engquist–Yang, 2019).** Let $f, g \in L^1_+(\mathbb{R}^d)$ be probability density functions with finite second moments ($\int_{\mathbb{R}^d} |x|^2 f(x)\, dx < \infty$ and $\int_{\mathbb{R}^d} |x|^2 g(x)\, dx < \infty$).

1. **Convexity with respect to shift:** Let $T : \mathbb{R}^d \to \mathbb{R}^d$ be the optimal quadratic transport map rearranging $f$ into $g$, and for a direction $\eta \in \mathbb{R}^d$ and shift $s \in \mathbb{R}$ set $f_s(x) := f(x - s \eta)$. Then $T_s(x) := T(x - s\eta)$ is the optimal quadratic transport map rearranging $f_s$ into $g$, and

$$
W_2^2(f_s, g) = W_2^2(f, g) + s^2 |\eta|^2 + 2s \int_{\mathbb{R}^d} \eta \cdot \bigl(x - T(x)\bigr)\, f(x)\, dx,
$$

which is a convex quadratic function of $s \in \mathbb{R}$ (reducing to $W_2^2(f_s, f) = s^2 |\eta|^2$ when $g = f$).
2. **Convexity with respect to dilation:** Let $A \in \mathbb{S}^d_{++}$ be a symmetric positive definite matrix with orthogonal eigendecomposition $A = O \Lambda O^\top$ ($\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_d)$, $\lambda_j > 0$), and let $\tilde{g}_A(y) := \det(A)^{-1} f(A^{-1} y)$ be the normalized density of $A_\# (f\, dx)$. Then $T(x) = A x$ is the optimal quadratic transport map rearranging $f$ into $\tilde{g}_A$, and

$$
W_2^2(f, \tilde{g}_A) = \int_{\mathbb{R}^d} |x - A x|^2 f(x)\, dx = \int_{\mathbb{R}^d} z^\top (I - \Lambda)^2 z\, f(O z)\, dz,
$$

which is convex with respect to the eigenvalues $(\lambda_1, \dots, \lambda_d) \in (0, \infty)^d$ for a fixed eigenbasis $O$.
3. **Convexity with respect to partial amplitude loss:** Let $\Omega = \Omega_1 \cup \Omega_2$ be a disjoint measurable partition of $\operatorname{supp}(g)$ with $\int_{\Omega_2} g > 0$, and for $\beta \in [0, 1]$ set $f_\beta(x) := \beta g(x)$ on $\Omega_1$ and $f_\beta(x) := g(x)$ on $\Omega_2$. Then $\beta \mapsto W_2^2\bigl(f_\beta / \int_\Omega f_\beta,\, g\bigr)$ is convex on $[0, 1]$.

**Proof sketch.** For (1), shifting the cyclically monotone optimal map $T$ by $s\eta$ preserves cyclical monotonicity because $\sum_i x_i \cdot (T_s(x_i) - T_s(x_{i-1})) = \sum_i (x_i - s\eta) \cdot (T(x_i - s\eta) - T(x_{i-1} - s\eta)) \ge 0$, so $T_s$ is optimal and substituting $u = x - s\eta$ in $\int |x - T_s(x)|^2 f_s(x)\, dx$ gives the quadratic identity. For (2), factoring $A = L^\top L$ shows $\sum_i x_i \cdot (A x_i - A x_{i-1}) = \frac{1}{2}\sum_i |L x_i - L x_{i-1}|^2 \ge 0$, establishing cyclical monotonicity of $T(x) = A x$; substituting $x = O z$ gives the diagonalized quadratic form convex in $(\lambda_1, \dots, \lambda_d)$ (and for isotropic combined shift-dilation $A_{s, \alpha}(x) = \alpha x + s$ with $\alpha > 0$, the same computation evaluates to $|s + (\alpha - 1)m|^2 + (\alpha - 1)^2 V$ where $m$ and $V$ are the mean and variance of $f$). For (3), reparameterizing $f_\beta / \int f_\beta = h_{\alpha(\beta)}$ with $\alpha(\beta) = \beta / (\beta \int_{\Omega_1} g + \int_{\Omega_2} g) - 1 \in [-1, 0]$ expresses $h_\alpha$ affinely in $\alpha$; convexity of $\mu \mapsto W_2^2(\mu, g)$ makes $\alpha \mapsto W_2^2(h_\alpha, g)$ convex and non-increasing on $[-1, 0]$, and composing with the concave map $\beta \mapsto \alpha(\beta)$ yields convexity in $\beta$.

## Depends on

- [Wasserstein distance](../wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Brenier's theorem](../brenier-s-theorem/brenier.md)

## Proof depends on

- [Wasserstein distance](../wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Brenier's theorem](../brenier-s-theorem/brenier.md)
- [Kantorovich duality attainment and $c$-cyclical monotonicity characterization](../geometric-and-dynamic-optimal-transport/kantorovich-duality-attainment-and-cyclical-monotonicity.md)

## Sources

- B. Engquist, B. D. Froese, and Y. Yang, [*Optimal transport for seismic full waveform inversion*](https://doi.org/10.4310/CMS.2016.v14.n8.a9), Commun. Math. Sci. 14(8) (2016), 2309–2330: Section 2.1 Theorem 1, Section 2.2 Lemma 1 and Theorem 3, Section 2.3 Theorem 4.
- B. Engquist and Y. Yang, [*Seismic imaging and optimal transport*](https://doi.org/10.4310/CIS.2019.v19.n2.a1), Commun. Inf. Syst. 19(2) (2019), 95–145: Section 5.1, Theorem 8.
- B. Engquist and B. D. Froese, [*Application of the Wasserstein metric to seismic signals*](https://doi.org/10.4310/CMS.2014.v12.n5.a7), Commun. Math. Sci. 12(5) (2014), 979–988: Section 1.
