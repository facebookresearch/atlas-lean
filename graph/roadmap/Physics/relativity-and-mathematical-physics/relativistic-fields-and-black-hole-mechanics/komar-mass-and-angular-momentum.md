# Komar mass, Komar angular momentum and the Smarr formula

**Definition.** For a Killing field $\xi$ and a closed oriented surface $S$, the Komar integral is $-\frac{1}{8\pi}\oint_S \star d\xi^\flat$. Taken at infinity for the stationary and axial Killing fields it gives the Komar mass $M$ and angular momentum $J$; it depends only on the homology class of $S$ where $R^a{}_b\xi^b = 0$, and for vacuum black holes $M = \kappa A/4\pi + 2\Omega_H J$.

Setting. $(M, g)$ is a smooth, oriented and time-oriented Lorentzian four-manifold of signature $(-, +, +, +)$ with Levi-Civita connection $\nabla$, Ricci tensor $R_{ab}$ and volume form $\epsilon_{abcd}$; units are $G = c = 1$. For a vector field $\xi$, $\xi^\flat = g(\xi, \cdot)$, and for a two-form $F$, $(\star F)_{ab} = \tfrac12 \epsilon_{abcd} F^{cd}$. Closed surfaces are compact, oriented, embedded and two-dimensional, and are oriented as boundaries of spacelike hypersurfaces with the convention of Wald (§11.2) under which the Schwarzschild solution of mass $M > 0$ has Komar mass $M$.

1. (Komar integral.) For a Killing field $\xi$, $(d\xi^\flat)_{ab} = 2\nabla_a\xi_b$, so $\star d\xi^\flat = \epsilon_{abcd}\nabla^c\xi^d$, and for a closed surface $S$

    $$
    K_\xi(S) = -\frac{1}{8\pi} \oint_S \star d\xi^\flat = -\frac{1}{8\pi} \oint_S \epsilon_{abcd} \nabla^c \xi^d .
    $$

2. (Conservation.) Every Killing field satisfies $\nabla_b \nabla^b \xi^a = -R^a{}_b \xi^b$. Hence on an open set $U$ where $R^a{}_b\xi^b = 0$, for instance a vacuum region of a solution of Einstein's equation with $\Lambda = 0$, the two-form $\star d\xi^\flat$ is closed, and $K_\xi(S_1) = K_\xi(S_2)$ whenever $S_1$ and $S_2$ are homologous oriented two-cycles in $U$.
3. (Komar mass and angular momentum.) Let $(M, g)$ be stationary and asymptotically flat, with a Killing field $\xi$ that is timelike near infinity and normalized by $g(\xi, \xi) \to -1$ there, and, if axisymmetric, a Killing field $\psi$ whose orbits are closed with period $2\pi$. For two-spheres $S_r$ in an asymptotically flat end, of coordinate radius $r$, the **Komar mass** and **Komar angular momentum** are

    $$
    M_K = \lim_{r \to \infty} K_\xi(S_r), \qquad J_K = \lim_{r \to \infty} \frac{1}{16\pi} \oint_{S_r} \star d\psi^\flat = -\frac12 \lim_{r \to \infty} K_\psi(S_r) .
    $$

    For the Kerr metric of [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md) with $\xi = \partial_t$ and $\psi = \partial_\phi$, the integrals over the spheres $t, r$ constant with $r > r_+$ do not depend on $r$, and $M_K = M$, $J_K = aM$.
4. (Smarr formula.) Let $(M, g)$ be a stationary, axisymmetric, asymptotically flat solution of the vacuum Einstein equation $R_{ab} = 0$ on its domain of outer communications, whose event horizon is a Killing horizon of $\chi = \xi + \Omega_H \psi$ for a constant $\Omega_H$, with surface gravity $\kappa$ as on [the zeroth-law page](killing-horizon-surface-gravity-zeroth-law.md) and cross-sections of area $A$. Then

    $$
    M_K = \frac{\kappa A}{4\pi} + 2\Omega_H J_K .
    $$

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Einstein field equation with matter and cosmological constant](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)
- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)
- [Surface gravity of a Killing horizon and the zeroth law](killing-horizon-surface-gravity-zeroth-law.md)

## Proof depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Einstein field equation with matter and cosmological constant](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)
- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)
- [Surface gravity of a Killing horizon and the zeroth law](killing-horizon-surface-gravity-zeroth-law.md)

## Remarks

In part 4, Stokes's theorem on a spacelike hypersurface between a horizon cross-section and infinity, part 2, and the constancy of $\kappa$ reduce the horizon integral of $\chi$ to $\kappa A/4\pi$. For Kerr, with $\kappa = \sqrt{M^2 - a^2}/(2Mr_+)$, $A = 8\pi M r_+$ ([irreducible mass](../../physical-cosmology/rotating-black-holes/kerr-irreducible-mass.md)) and $\Omega_H = a/(2Mr_+)$ ([frame dragging](../../physical-cosmology/rotating-black-holes/kerr-frame-dragging.md)), the right side of the Smarr formula is $\sqrt{M^2 - a^2} + a^2/r_+ = M$. Outside vacuum, the difference $K_\xi(S_2) - K_\xi(S_1)$ is a volume integral of $R_{ab}$, which Einstein's equation turns into an integral of the matter stress–energy.

## Sources

- A. Komar, "Covariant conservation laws in general relativity", *Physical Review* 113 (1959), 934–936. https://doi.org/10.1103/PhysRev.113.934
- L. Smarr, "Mass formula for Kerr black holes", *Physical Review Letters* 30 (1973), 71–73. https://doi.org/10.1103/PhysRevLett.30.71
- J. M. Bardeen, B. Carter and S. W. Hawking, "The four laws of black hole mechanics", *Communications in Mathematical Physics* 31 (1973), 161–170. https://doi.org/10.1007/BF01645742
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984. https://doi.org/10.7208/chicago/9780226870373.001.0001, §11.2 (Komar mass of a stationary spacetime) and §12.3 (mass and angular momentum of the Kerr solution).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §19.8 (gravitational field energy) and §27.10 (black-hole entropy).
