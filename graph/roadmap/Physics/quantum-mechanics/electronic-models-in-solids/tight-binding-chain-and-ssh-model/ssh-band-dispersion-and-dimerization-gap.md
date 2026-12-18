# SSH band dispersion and symmetry-breaking dimerization gap

Dimerizing the one-dimensional tight-binding chain with alternating hoppings $t_1, t_2 > 0$ splits the dispersion into $E_\pm(k) = \varepsilon_0 \pm \sqrt{t_1^2 + t_2^2 + 2t_1 t_2\cos(2ka)}$ and opens an exact band gap $2|t_1 - t_2|$ at the folded zone boundary $k = \pm\pi/(2a)$.

**Theorem.** Consider the Su–Schrieffer–Heeger Bloch Hamiltonian $h(k)$ with unit-cell length $a_{\mathrm{cell}} = 2a > 0$, on-site energy $\varepsilon_0 \in \mathbb{R}$, and real hoppings $t_1, t_2$.

**1. Two-band dispersion.** For every $k$ in the folded Brillouin zone $[-\pi/(2a), \pi/(2a)]$, the eigenvalues of $h(k)$ are

$$
E_\pm(k) = \varepsilon_0 \pm \sqrt{t_1^2 + t_2^2 + 2t_1 t_2\cos(2ka)}.
$$

**2. Exact dimerization band gap ($t_1, t_2 > 0$).** Assume $t_1 > 0$ and $t_2 > 0$. Then the band separation $E_+(k) - E_-(k)$ attains its minimum over $[-\pi/(2a), \pi/(2a)]$ at the folded zone boundaries $k = \pm\pi/(2a)$ (where $\cos(2ka) = -1$), giving an exact spectral gap of width

$$
\Delta E = E_+\!\left(\pm\frac{\pi}{2a}\right) - E_-\!\left(\pm\frac{\pi}{2a}\right) = 2|t_1 - t_2|.
$$

The gap is strictly positive if and only if single-site translational symmetry is broken ($t_1 \ne t_2$). The total spectrum is the union of two symmetric closed bands:

$$
\sigma(H_{\mathrm{SSH}}) = [\varepsilon_0 - (t_1 + t_2),\ \varepsilon_0 - |t_1 - t_2|] \cup [\varepsilon_0 + |t_1 - t_2|,\ \varepsilon_0 + (t_1 + t_2)].
$$

**3. Undimerized limit ($t_1 = t_2 = t > 0$).** Restoring single-site translational symmetry ($t_1 = t_2 = t > 0$) closes the gap ($\Delta E = 0$) and reduces the eigenvalues to

$$
E_\pm(k) = \varepsilon_0 \pm 2t|\cos(ka)|, \qquad k \in \left[-\frac{\pi}{2a}, \frac{\pi}{2a}\right],
$$

which is the exact Brillouin-zone folding of the uniform-chain dispersion $\varepsilon_0 - 2t\cos(ka)$ from $[-\pi/a, \pi/a]$ onto $[-\pi/(2a), \pi/(2a)]$.

If instead $t_1 t_2 < 0$, the minimum separation $2||t_1| - |t_2||$ occurs at $k = 0$ rather than $k = \pm\pi/(2a)$.

## Context

Demonstrates Peierls band-gap opening by symmetry breaking: replacing uniform hopping with alternating $t_1 \ne t_2$ doubles the unit cell, folds the Brillouin zone in half, and opens a spectral gap of exact width $2|t_1 - t_2|$ at the folded zone boundary.

## Depends on

- [Su–Schrieffer–Heeger dimerized tight-binding chain model](su-schrieffer-heeger-chain-model.md)
- [Dispersion and bandwidth of the one-dimensional nearest-neighbor tight-binding chain](one-dimensional-tight-binding-band-dispersion.md)

## Proof depends on

- [Su–Schrieffer–Heeger dimerized tight-binding chain model](su-schrieffer-heeger-chain-model.md)

## Expansion

The shifted matrix $h(k) - \varepsilon_0 I_2$ is traceless Hermitian with determinant $-|t_1 + t_2 e^{-2ika}|^2 = -(t_1^2 + t_2^2 + 2t_1 t_2\cos(2ka))$, so its eigenvalues are $\pm\sqrt{t_1^2 + t_2^2 + 2t_1 t_2\cos(2ka)}$. Since $t_1 t_2 > 0$, $\cos(2ka) \ge -1$ with equality on $[-\pi/(2a), \pi/(2a)]$ precisely at $k = \pm\pi/(2a)$, where $t_1^2 + t_2^2 - 2t_1 t_2 = (t_1 - t_2)^2$ gives minimum separation $2|t_1 - t_2|$. At $t_1 = t_2 = t$, $\sqrt{2t^2(1 + \cos(2ka))} = 2t|\cos(ka)|$.

## Sources

- W. P. Su, J. R. Schrieffer and A. J. Heeger, "Soliton excitations in polyacetylene", *Physical Review B* 22, 2099–2111 (1980), Section II, [doi.org](https://doi.org/10.1103/PhysRevB.22.2099).
- J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators* (Lecture Notes in Physics 919, Springer, 2016), Section 1.2, Eqs. (1.13)–(1.17), [doi.org](https://doi.org/10.1007/978-3-319-25607-8).
