# Komar mass, Komar angular momentum and the Smarr formula

**Definition (Wald, §11.2 and §12.3 (not read; unverified)).** For a Killing field $\xi$ and closed oriented surface $S$, the Komar integral $-\frac{1}{8\pi}\oint_S \star d\xi^\flat$ defines Komar mass $M$ and angular momentum $J$ at infinity, is homology-invariant where $R^a{}_b\xi^b = 0$, and satisfies $M = \kappa A/4\pi + 2\Omega_H J$ for stationary vacuum black holes.

Setting. $(M, g)$ is a smooth, oriented and time-oriented Lorentzian four-manifold of signature $(-, +, +, +)$ with Levi-Civita connection $\nabla$, Ricci tensor $R_{ab}$ and volume form $\epsilon_{abcd}$; units are $G = c = 1$. For a vector field $\xi$, $\xi^\flat = g(\xi, \cdot)$, and for a two-form $F$, $(\star F)_{ab} = \tfrac12 \epsilon_{abcd} F^{cd}$. Closed surfaces are compact, oriented, embedded and two-dimensional, and are oriented as boundaries of spacelike hypersurfaces with the convention of Wald (§11.2 (not read; unverified)) under which the Schwarzschild solution of mass $M > 0$ has Komar mass $M$.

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

## Sources

- R. M. Wald, *General Relativity*, University of Chicago Press, 1984, §11.2 and §12.3 (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §19.8 and §27.10 (not read; unverified).
