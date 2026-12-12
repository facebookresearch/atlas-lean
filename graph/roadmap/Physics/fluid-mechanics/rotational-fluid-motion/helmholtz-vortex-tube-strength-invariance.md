# Helmholtz first and second vorticity theorems for vortex tubes

Because vorticity $\boldsymbol{\omega} = \nabla\times\mathbf{u}$ is divergence-free, the flux (strength) $\Gamma = \iint_S \boldsymbol{\omega}\cdot d\mathbf{S}$ is identical across every cross-section of a vortex tube, so a vortex tube of nonzero strength cannot terminate in the interior of a fluid.

**Theorem (Helmholtz I & II).** Let $U \subseteq \mathbb{R}^3$ be open and let $\mathbf{u} \in C^2(U;\mathbb{R}^3)$ be a velocity field with vorticity $\boldsymbol{\omega} = \nabla\times\mathbf{u} \in C^1(U;\mathbb{R}^3)$. Let $V \subset U$ be a compact oriented vortex-tube segment bounded by two disjoint smooth cross-sectional disks $S_1, S_2$ (oriented consistently along the tube) and a lateral smooth surface $S_{\mathrm{lat}}$ tangent to $\boldsymbol{\omega}$ at every point ($\boldsymbol{\omega}\cdot\mathbf{n} = 0$ on $S_{\mathrm{lat}}$).

**1. Invariance of vortex-tube strength (Helmholtz I).** Because $\nabla\cdot\boldsymbol{\omega} = 0$ identically on $U$, the vorticity flux (**strength**) through $S_1$ equals that through $S_2$:

$$
\Gamma(S_1) := \iint_{S_1} \boldsymbol{\omega}\cdot d\mathbf{S} = \iint_{S_2} \boldsymbol{\omega}\cdot d\mathbf{S} =: \Gamma(S_2),
$$

and by Stokes' theorem equals the circulation $\oint_{\partial S_i} \mathbf{u}\cdot d\boldsymbol{\ell}$ around the boundary loop of each cross-section.

**2. Non-termination of vortex tubes (Helmholtz II).** A vortex tube with nonzero strength $\Gamma \ne 0$ cannot end at an interior point of $U$ (where its cross-sectional area shrinks to zero while $\boldsymbol{\omega}$ remains bounded).

*Formalization note.* The declaration parametrizes the tube by a map $F$ on $D \times [0,1)$, with $D$ the closed unit disk, that is $C^2$ on an open neighborhood of this cylinder, injective with bijective derivative on it, and maps it into $U$. The cross-sections are $S_r = F(D \times \{r\})$ with area vector $N = \partial_{z_1}F \times \partial_{z_2}F$, and tangency of $\boldsymbol{\omega}$ to the lateral surface is stated in these coordinates. The strength and circulation identities are stated for every $r \in [0,1)$. Helmholtz II is stated as: if $\Gamma(S_0) \ne 0$, there cannot simultaneously be uniform convergence $F(z,r) \to a \in U$ as $r \to 1^-$, a bound on $\|\boldsymbol{\omega}(F(z,r))\|$ for all $r$ near $1$, and areas $A(r) \to 0$.

## Context

Purely kinematic conservation laws of vorticity geometry (valid for both inviscid and viscous, compressible and incompressible smooth flows because they rely only on $\nabla\cdot(\nabla\times\mathbf{u}) = 0$).

Tong (*Fluid Mechanics*, §2.2.2, p. 30) gives a tube extending to infinity and a vortex loop as examples.

## Expansion

Apply the Gauss divergence theorem to $\boldsymbol{\omega}$ on the tube segment $V$:

$$
0 = \iiint_V (\nabla\cdot\boldsymbol{\omega})\,dV = \iint_{S_2} \boldsymbol{\omega}\cdot d\mathbf{S} - \iint_{S_1} \boldsymbol{\omega}\cdot d\mathbf{S} + \iint_{S_{\mathrm{lat}}} \boldsymbol{\omega}\cdot\mathbf{n}\,dS.
$$

Since $\boldsymbol{\omega}\cdot\mathbf{n} = 0$ on $S_{\mathrm{lat}}$, $\Gamma(S_1) = \Gamma(S_2)$. If the cross-section area $|S_2| \to 0$ inside a compact subset of $U$ where $|\boldsymbol{\omega}| \le M$, then $|\Gamma(S_1)| \le M|S_2| \to 0$, contradicting $\Gamma(S_1) \ne 0$.

Statement prerequisites:

- [The vorticity equation of an ideal incompressible fluid](vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Sources

- H. Helmholtz, "Über Integrale der hydrodynamischen Gleichungen, welche den Wirbelbewegungen entsprechen", *Journal für die reine und angewandte Mathematik* 55, 25–55 (1858), [doi.org](https://doi.org/10.1515/crll.1858.55.25).
- G. K. Batchelor, *An Introduction to Fluid Dynamics* (Cambridge University Press, 1967), Section 2.6, pp. 92–95, [Cambridge Core](https://doi.org/10.1017/CBO9780511800955).
- D. Tong, *Fluid Mechanics* (University of Cambridge lecture notes), Chapter 2, Section 2.2.2, p. 30 (the infinite-tube and vortex-loop examples), [lecture notes PDF](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf).
