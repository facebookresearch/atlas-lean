# Linear Stark effect in the $n = 2$ manifold of hydrogen

In a uniform static electric field $\mathcal{E}\hat{\mathbf{z}}$, the dipole perturbation $H_S = e\mathcal{E}z$ couples $|2,0,0\rangle$ and $|2,1,0\rangle$ with matrix element $-3 e a_0\mathcal{E}$, splitting the four-fold $n = 2$ hydrogen shell linearly into levels $E_2 \pm 3 e a_0\mathcal{E}$ and a doubly degenerate unshifted pair $E_2$.

**Theorem.** Consider the nonrelativistic spinless hydrogen atom ($Z = 1$, Bohr radius $a_0 > 0$, elementary charge $e > 0$) in a uniform static electric field $\mathbf{E} = \mathcal{E}\hat{\mathbf{z}}$ ($\mathcal{E} \in \mathbb{R}$), with electric-dipole Stark perturbation $H_S = e\mathcal{E}z = e\mathcal{E}r\cos\theta$. On the four-dimensional $n = 2$ degenerate eigenspace $\mathcal{E}_2$ spanned by the orthonormal eigenstates $|2,0,0\rangle$, $|2,1,0\rangle$, $|2,1,+1\rangle$, and $|2,1,-1\rangle$ of energy $E_2$:

**1. Secular matrix elements.** Because $[L_z, z] = 0$ and $z$ has odd spatial parity ($\mathbf{r} \mapsto -\mathbf{r}$), every diagonal matrix element and every off-diagonal element with $m \ne m'$ or equal parity vanishes identically. The sole nonzero matrix element of $z$ in $\mathcal{E}_2$ is

$$
\langle 2, 0, 0 | z | 2, 1, 0 \rangle = \langle 2, 1, 0 | z | 2, 0, 0 \rangle = -3 a_0.
$$

**2. First-order energy splitting and parabolic eigenstates.** Diagonalizing the $4\times 4$ secular matrix $P_{\mathcal{E}_2} H_S P_{\mathcal{E}_2}$ yields the exact first-order energy levels and good eigenstates:

- $E_2 + 3 e a_0 \mathcal{E}$ for $|\psi_+\rangle = (|2,0,0\rangle - |2,1,0\rangle)/\sqrt{2}$ (permanent dipole moment $-3ea_0\hat{\mathbf{z}}$);
- $E_2 - 3 e a_0 \mathcal{E}$ for $|\psi_-\rangle = (|2,0,0\rangle + |2,1,0\rangle)/\sqrt{2}$ (permanent dipole moment $+3ea_0\hat{\mathbf{z}}$);
- $E_2$ (unshifted, doubly degenerate) for $|2,1,+1\rangle$ and $|2,1,-1\rangle$.

Thus the accidental $l$-degeneracy of the Coulomb potential produces a first-order Stark shift linear in $\mathcal{E}$, provided $|3 e a_0 \mathcal{E}|$ exceeds the fine-structure and Lamb splittings while remaining small compared to $|E_3 - E_2|$.

## Context

Archetypal application of degenerate first-order perturbation theory in atomic physics, contrasting with parity-definite non-degenerate ground states where the linear Stark shift vanishes.

## Depends on

- [Degenerate first-order Rayleigh–Schrödinger perturbation theory](degenerate-first-order-perturbation-theory.md)
- [Hydrogen 2s radial function](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/hydrogen-radial20.md)
- [Hydrogen 2p radial function](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/hydrogen-radial21.md)

## Proof depends on

- [Degenerate first-order Rayleigh–Schrödinger perturbation theory](degenerate-first-order-perturbation-theory.md)
- [Hydrogen 2s radial function](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/hydrogen-radial20.md)
- [Hydrogen 2p radial function](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/hydrogen-radial21.md)

## Expansion

Factor $\langle 2,0,0|r\cos\theta|2,1,0\rangle$ into its radial and angular integrals using $R_{20}(r) = (2 a_0^3)^{-1/2}(1 - r/(2a_0))e^{-r/(2a_0)}$, $R_{21}(r) = (24 a_0^3)^{-1/2}(r/a_0)e^{-r/(2a_0)}$, $Y_{00} = (4\pi)^{-1/2}$, and $Y_{10} = \sqrt{3/(4\pi)}\cos\theta$. The angular integral is $\frac{1}{\sqrt{3}}$, and substituting $u = r/a_0$ evaluates the radial integral to $(a_0/\sqrt{48})(24 - 60) = -3\sqrt{3}\,a_0$; multiplying by $1/\sqrt{3}$ yields $-3a_0$. The off-diagonal $2\times 2$ secular block with entries $-3ea_0\mathcal{E}$ has eigenvalues $\pm 3ea_0\mathcal{E}$ and eigenvectors $(1, \mp 1)^\mathsf{T}/\sqrt{2}$.

## Sources

- J. J. Sakurai and J. Napolitano, *Modern Quantum Mechanics*, 3rd ed. (Cambridge University Press, 2020), Section 5.2.1, pp. 303–305, [doi.org](https://doi.org/10.1017/9781108587280).
- L. D. Landau and E. M. Lifshitz, *Quantum Mechanics (Non-Relativistic Theory)*, 3rd ed. (Pergamon, 1977), Section 77, pp. 285–289.
