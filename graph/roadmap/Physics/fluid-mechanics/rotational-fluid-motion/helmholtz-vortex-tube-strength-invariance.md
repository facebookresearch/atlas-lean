# Helmholtz first and second vorticity theorems for vortex tubes

The flux (strength) $\Gamma = \iint_S \boldsymbol{\omega}\cdot d\mathbf{S}$ is identical across every cross-section of a vortex tube satisfying the hypotheses below, and a vortex tube of nonzero strength cannot terminate at an interior point under the endpoint conditions in item 2.

**Theorem (Helmholtz I & II).** Let $U \subseteq \mathbb{R}^3$ be open and let $\mathbf{u},\boldsymbol{\omega}:\mathbb{R}^3\to\mathbb{R}^3$ be fields with $\mathbf{u}\in C^2(U;\mathbb{R}^3)$ and $\boldsymbol{\omega}\in C^1(U;\mathbb{R}^3)$. Assume $\boldsymbol{\omega}=\nabla\times\mathbf{u}$ on $U$, where, for every $x\in U$ and $i\in\{0,1,2\}$,
$$
\omega(x)_i = D\mathbf{u}(x)(e_{i+1})_{i+2} - D\mathbf{u}(x)(e_{i+2})_{i+1},
$$
with indices taken cyclically modulo $3$ and $e_i$ the standard coordinate vectors. All derivatives are ordinary ambient derivatives.

Let $D=\{z\in\mathbb{R}^2:\|z\|\le 1\}$ be the closed unit disk, let $O\subseteq\mathbb{R}^2\times\mathbb{R}$ be open with $D\times[0,1)\subseteq O$, and let $F:\mathbb{R}^2\times\mathbb{R}\to\mathbb{R}^3$ be $C^2$ on $O$. Assume that $F$ is injective on $D\times[0,1)$, that $DF(z,t):\mathbb{R}^2\times\mathbb{R}\to\mathbb{R}^3$ is bijective for every $(z,t)\in D\times[0,1)$, and that $F(D\times[0,1))\subseteq U$. The parameter $t$ indexes cross-sections $S_t=\{F(z,t):z\in D\}$.

For $0\le s<t<1$, write $V=F(D\times[s,t])$ for the vortex-tube segment with cross-sectional disks $S_s,S_t$ and lateral surface $S_{\mathrm{lat}}=F(\partial D\times[s,t])$. Orient every cross-section by
$$
N(z,t)=\partial_1F(z,t)\times\partial_2F(z,t),
\qquad
\partial_jF(z,t)=DF(z,t)(e_j,0)\quad(j=1,2),
$$
where $e_1,e_2$ are the standard coordinate vectors of $\mathbb{R}^2$. These are consistent along-tube orientations, opposite to the outward orientation at one end. Its boundary loop has the positive parameterization
$$
c(\theta)=(\cos\theta,\sin\theta),\qquad
\gamma_t(\theta)=F(c(\theta),t),\qquad 0\le\theta\le2\pi.
$$
Assume lateral tangency in the precise form
$$
\boldsymbol{\omega}(F(c(\theta),t))\cdot
\bigl(\gamma_t'(\theta)\times\partial_tF(c(\theta),t)\bigr)=0
\quad\text{for every }\theta\in\mathbb{R},\ 0\le t<1,
\qquad
\partial_tF(z,t)=DF(z,t)(0,1).
$$
Define strength, cross-sectional area, and circulation by
$$
\Gamma(t)=\int_D\boldsymbol{\omega}(F(z,t))\cdot N(z,t)\,dz,\qquad
A(t)=\int_D\|N(z,t)\|\,dz,\qquad
C(t)=\int_0^{2\pi}\mathbf{u}(\gamma_t(\theta))\cdot\gamma_t'(\theta)\,d\theta,
$$
using ordinary Euclidean volume measure on $D$ and the indicated oriented interval integral for $C(t)$.

The vorticity is divergence-free throughout $U$:
$$
\nabla\cdot\boldsymbol{\omega}(x):=\operatorname{tr}(D\boldsymbol{\omega}(x))=0
\qquad\text{for every }x\in U.
$$

**1. Invariance of vortex-tube strength (Helmholtz I).** The vorticity flux (**strength**) through $S_s$ equals that through $S_t$ for every $s,t\in[0,1)$:
$$
\Gamma(S_s):=\iint_{S_s}\boldsymbol{\omega}\cdot d\mathbf{S}
=\Gamma(s)=\Gamma(t)
=\iint_{S_t}\boldsymbol{\omega}\cdot d\mathbf{S}=:\Gamma(S_t),
$$
and equals the circulation $\oint_{\partial S_t}\mathbf{u}\cdot d\boldsymbol{\ell}$ around the boundary loop of each cross-section:
$$
\Gamma(t)=C(t)\qquad\text{for every }t\in[0,1).
$$

**2. Non-termination of vortex tubes (Helmholtz II).** If $\Gamma(0)\ne0$, there do not exist an interior point $a\in U$ and a real number $M\ge0$ satisfying all of the following conditions:

- The sections converge uniformly to $a$ as $t\to1^-$: for every $\varepsilon>0$, there is $\delta>0$ such that $\|F(z,t)-a\|<\varepsilon$ for every $1-\delta<t<1$ and every $z\in D$.
- Vorticity is eventually uniformly bounded on the sections: there is $\delta>0$ such that $\|\boldsymbol{\omega}(F(z,t))\|\le M$ for every $1-\delta<t<1$ and every $z\in D$.
- The cross-sectional area satisfies $\lim_{t\to1^-}A(t)=0$.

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
