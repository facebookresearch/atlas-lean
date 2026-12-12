# Helmholtz first and second vorticity theorems for vortex tubes

Because vorticity $\boldsymbol{\omega} = \nabla\times\mathbf{u}$ is divergence-free, the flux (strength) $\Gamma = \iint_S \boldsymbol{\omega}\cdot d\mathbf{S}$ is identical across every cross-section of a vortex tube, so a vortex tube of nonzero strength cannot terminate in the interior of a fluid.

**Theorem (Helmholtz I & II).** Let $U \subseteq \mathbb{R}^3$ be open and let $\mathbf{u} \in C^2(U;\mathbb{R}^3)$ be a velocity field with vorticity $\boldsymbol{\omega} = \nabla\times\mathbf{u} \in C^1(U;\mathbb{R}^3)$.

Write $D=\{z\in\mathbb{R}^2:\|z\|\leq 1\}$. Let $F:\mathbb{R}^2\times\mathbb{R}\to\mathbb{R}^3$ be $C^2$ on an open neighborhood $O$ of $D\times[0,1)$, injective on $D\times[0,1)$, with bijective derivative at every point of this cylinder, and with $F(D\times[0,1))\subseteq U$. For $0\leq s<t<1$, let $V=F(D\times[s,t])\subset U$ be the compact oriented vortex-tube segment bounded by the two disjoint $C^2$ cross-sectional disks $S_1=S_s=F(D\times\{s\})$ and $S_2=S_t=F(D\times\{t\})$ and the lateral $C^2$ surface $S_{\mathrm{lat}}=F(\partial D\times[s,t])$.

The disks are oriented consistently along the tube by the area vector
$N(z,r)=\partial_{z_1}F(z,r)\times\partial_{z_2}F(z,r)$, opposite to the outward-boundary orientation at one end. Their induced positively oriented boundary loops are
$\gamma_r(\theta)=F((\cos\theta,\sin\theta),r)$ for $0\leq\theta\leq2\pi$.
The lateral surface is tangent to $\boldsymbol{\omega}$ at every point ($\boldsymbol{\omega}\cdot\mathbf{n}=0$ on $S_{\mathrm{lat}}$); in these coordinates this means
$\boldsymbol{\omega}(\gamma_r(\theta))\cdot(\gamma_r'(\theta)\times\partial_rF((\cos\theta,\sin\theta),r))=0$
for every $\theta\in\mathbb{R}$ and $r\in[0,1)$.

The strength and area of each cross-section are
$\Gamma(S_r)=\int_D\boldsymbol{\omega}(F(z,r))\cdot N(z,r)\,dz$
and $A(r)=\int_D\|N(z,r)\|\,dz$, using Lebesgue measure on $D$.
Its boundary circulation is
$\oint_{\partial S_r}\mathbf{u}\cdot d\boldsymbol{\ell}
=\int_0^{2\pi}\mathbf{u}(\gamma_r(\theta))\cdot\gamma_r'(\theta)\,d\theta$.

**1. Invariance of vortex-tube strength (Helmholtz I).** Because $\nabla\cdot\boldsymbol{\omega} = 0$ identically on $U$, the vorticity flux (**strength**) through $S_1$ equals that through $S_2$:

$$
\Gamma(S_1) := \iint_{S_1} \boldsymbol{\omega}\cdot d\mathbf{S} = \iint_{S_2} \boldsymbol{\omega}\cdot d\mathbf{S} =: \Gamma(S_2),
$$

and by Stokes' theorem equals the circulation $\oint_{\partial S_i} \mathbf{u}\cdot d\boldsymbol{\ell}$ around the boundary loop of each cross-section. These strength and circulation identities hold for every cross-section $S_r$, $r\in[0,1)$.

**2. Non-termination of vortex tubes (Helmholtz II).** A vortex tube with nonzero strength $\Gamma(S_0)\ne0$ cannot end at an interior point $a\in U$ where its cross-sectional area shrinks to zero while $\boldsymbol{\omega}$ remains bounded. Precisely, there cannot simultaneously be uniform convergence $F(z,r)\to a$ for $z\in D$ as $r\to1^-$, a finite constant $M\geq0$ such that $\|\boldsymbol{\omega}(F(z,r))\|\leq M$ for every $z\in D$ and all $r<1$ sufficiently close to $1$, and $A(r)\to0$ as $r\to1^-$. The half-open parameter interval describes the possible endpoint; every closed subsegment is compact.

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
