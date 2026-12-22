# Magnetic pressure and tension

Take the magnetic force law of Newtonian ideal MHD, neglecting displacement current. Let $B:U\to\mathbb R^3$ be any $C^1$ magnetic field on an open set $U\subseteq\mathbb R^3$. Use constant permeability $\mu_0>0$ and the current density $J=\mu_0^{-1}\nabla\times B$. Write $p_m=|B|^2/(2\mu_0)$ for magnetic pressure and $\Pi=p+p_m$ for total pressure when the gas pressure is $p$.

**Theorem.** The Lorentz force on a unit volume splits into a tension term and a pressure term:

$$
J\times B=\frac{1}{\mu_0}(B\cdot\nabla)B-\nabla p_m.
$$

The identity requires no condition on $\nabla\cdot B$.

## Depends on

- [Current and magnetic force in ideal MHD](ideal-mhd-dynamics.md)

## Proof depends on

- [Curl from coordinate derivatives](../../fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-curl.md)
- [Euclidean cross product](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md)
- [Vector triple product identity](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross-cross-eq-smul-sub-smul.md)

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, §3.1.3, pp. 13–14, (3.11), (3.13)–(3.15), (3.18). The component calculation (3.13) uses arbitrary first derivatives.
- T. Van Doorsselaere, N. Magyar, M. V. Sieyra and M. Goossens, [*The magnetohydrodynamic equations in terms of waveframe variables*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/magnetohydrodynamic-equations-in-terms-of-waveframe-variables/1BE5B5C90D7C79991BF89ACCEC467760), J. Plasma Phys. 90 (2024), 905900113, §2.1, p. 3, (2.2) and the definitions following (2.5): the same split in the fluid acceleration, using $\mu$ for $\mu_0$.
