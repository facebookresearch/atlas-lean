# Modular S-matrix and Verlinde verification for the Ising category

Equipping the Ising fusion category with its canonical unitary ribbon braiding produces the unitary symmetric modular $S$-matrix $S = \frac{1}{2} [[1, \sqrt{2}, 1], [\sqrt{2}, 0, -\sqrt{2}], [1, -\sqrt{2}, 1]]$, for which the Verlinde formula reproduces all $27$ Ising fusion coefficients.

Let $\mathrm{Ising}$ be the [Ising fusion category](ising-fusion-category-and-quantum-dimensions.md) with simple objects $(1, \sigma, \psi)$, [quantum dimensions](quantum-dimension-and-global-dimension.md) $(d_1, d_\sigma, d_\psi) = (1, \sqrt{2}, 1)$, and total quantum dimension $\mathcal{D} = 2$. Equip $\mathrm{Ising}$ with the canonical unitary braiding [$R$-symbols](braiding-r-symbols-and-hexagon-equations.md) (corresponding to chiral central charge $c_- \equiv 1/2 \pmod 8$)

$$
R^{\psi\psi}_1 = -1, \qquad R^{\sigma\psi}_\sigma = R^{\psi\sigma}_\sigma = -i, \qquad R^{\sigma\sigma}_1 = e^{-i\pi/8}, \qquad R^{\sigma\sigma}_\psi = e^{3i\pi/8},
$$

and $R^{1 a}_a = R^{a 1}_a = 1$, which solve both skeletal hexagon equations together with $[F^{\sigma\sigma\sigma}_\sigma]$ and determine the [ribbon twists](ribbon-categories-and-topological-twists.md) $\theta_1 = 1$, $\theta_\sigma = e^{i\pi/8}$, and $\theta_\psi = -1$.

**Theorem (Ising modular matrices and Verlinde verification).**

1. The normalized [$S$-matrix](modular-s-and-t-matrices.md) and $T$-matrix in the basis $(1, \sigma, \psi)$ are

$$
S = \frac{1}{2} \begin{pmatrix} 1 & \sqrt{2} & 1 \\ \sqrt{2} & 0 & -\sqrt{2} \\ 1 & -\sqrt{2} & 1 \end{pmatrix}, \qquad T = \operatorname{diag}(1, e^{i\pi/8}, -1).
$$

2. $S$ is real, symmetric, and orthogonal ($S^T = S$ and $S^\dagger S = S^2 = I_3$), hence invertible ($\det S = -1 \ne 0$). Therefore $\mathrm{Ising}$ is a unitary [modular tensor category](modular-tensor-category-and-nondegeneracy.md), with Gauss sum $\tau_+ = 1 + 2 e^{i\pi/8} - 1 = 2 e^{i\pi/8}$ satisfying $(ST)^3 = (\tau_+ / \mathcal{D}) S^2 = e^{i\pi/8} I_3$.
3. The [Verlinde formula](verlinde-formula.md) $N_{ab}^c = \sum_{x \in \{1, \sigma, \psi\}} S_{ax} S_{bx} \overline{S_{cx}} / S_{1x}$ (with strictly positive denominators $S_{1,1} = S_{1,\psi} = 1/2$ and $S_{1,\sigma} = \sqrt{2}/2$) reproduces every Ising fusion coefficient; in particular,

$$
N_{\sigma,\sigma}^1 = \frac{(\sqrt{2}/2)^2 (1/2)}{1/2} + 0 + \frac{(-\sqrt{2}/2)^2 (1/2)}{1/2} = \frac{1}{2} + \frac{1}{2} = 1,
$$

$$
N_{\sigma,\sigma}^\psi = \frac{(\sqrt{2}/2)^2 (1/2)}{1/2} + 0 + \frac{(-\sqrt{2}/2)^2 (1/2)}{1/2} = \frac{1}{2} + \frac{1}{2} = 1,
$$

$$
N_{\sigma,\sigma}^\sigma = \frac{(\sqrt{2}/2)^2 (\sqrt{2}/2)}{1/2} + 0 + \frac{(-\sqrt{2}/2)^2 (-\sqrt{2}/2)}{1/2} = \frac{\sqrt{2}}{2} - \frac{\sqrt{2}}{2} = 0.
$$

All eight unitary modular Ising categories (indexed by $\theta_\sigma = e^{i\pi(2m+1)/8}$, $m \in \{0, \dots, 7\}$) share this identical modular $S$-matrix.

## Depends on

- [Quantum dimensions and global categorical dimension](quantum-dimension-and-global-dimension.md)
- [Braiding R-symbols and the skeletal hexagon equations](braiding-r-symbols-and-hexagon-equations.md)
- [Ribbon fusion categories and topological twists](ribbon-categories-and-topological-twists.md)
- [Modular S- and T-matrices and Gauss sums](modular-s-and-t-matrices.md)
- [Non-degenerate braiding and modular tensor categories](modular-tensor-category-and-nondegeneracy.md)
- [The Verlinde formula for modular tensor categories](verlinde-formula.md)
- [Ising fusion ring, quantum dimensions, and non-invertibility](ising-fusion-category-and-quantum-dimensions.md)

## Proof depends on

- [Quantum dimensions and global categorical dimension](quantum-dimension-and-global-dimension.md)
- [Braiding R-symbols and the skeletal hexagon equations](braiding-r-symbols-and-hexagon-equations.md)
- [Ribbon fusion categories and topological twists](ribbon-categories-and-topological-twists.md)
- [Modular S- and T-matrices and Gauss sums](modular-s-and-t-matrices.md)
- [Non-degenerate braiding and modular tensor categories](modular-tensor-category-and-nondegeneracy.md)
- [The Verlinde formula for modular tensor categories](verlinde-formula.md)
- [Ising fusion ring, quantum dimensions, and non-invertibility](ising-fusion-category-and-quantum-dimensions.md)

## Sources

- [A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006), 2–111, Appendices E.3–E.4 and Table 1](https://doi.org/10.1016/j.aop.2005.10.005)
- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Section 8.14 and Section 8.24](https://doi.org/10.1090/surv/205)
