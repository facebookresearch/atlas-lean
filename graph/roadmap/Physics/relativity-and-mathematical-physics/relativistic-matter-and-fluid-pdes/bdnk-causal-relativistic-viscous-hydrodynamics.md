# Bemfica–Disconzi–Noronha causal first-order relativistic viscous hydrodynamics

A first-order relativistic theory of viscous fluids, with general hydrodynamic frames, is causal and has a locally well-posed initial value problem in the full nonlinear regime, with or without coupling to Einstein's equations, provided its transport coefficients satisfy explicit inequalities.

Setting: signature $(-,+,+,+)$, units $G=c=1$. On a spacetime $(M,g)$ consider a fluid with energy density $\varepsilon$, pressure $P=P(\varepsilon)$ with $0< c_s^2=dP/d\varepsilon<1$, $\varepsilon+P>0$, and unit timelike velocity $u$; let $\Delta^{\mu\nu}=g^{\mu\nu}+u^\mu u^\nu$ and $\sigma^{\mu\nu}=\frac12\Delta^{\mu\alpha}\Delta^{\nu\beta}\left(\nabla_\alpha u_\beta+\nabla_\beta u_\alpha-\frac23\Delta_{\alpha\beta}\nabla_\lambda u^\lambda\right)$. The Bemfica–Disconzi–Noronha–Kovtun stress tensor is

$$
T^{\mu\nu}=(\varepsilon+\mathcal{A})u^\mu u^\nu+(P+\Pi)\Delta^{\mu\nu}-2\eta\,\sigma^{\mu\nu}+u^\mu\mathcal{Q}^\nu+u^\nu\mathcal{Q}^\mu,
$$

with the first-order corrections

$$
\mathcal{A}=\tau_\varepsilon\left(u^\alpha\nabla_\alpha\varepsilon+(\varepsilon+P)\nabla_\alpha u^\alpha\right),\qquad \Pi=-\zeta\nabla_\alpha u^\alpha+\tau_P\left(u^\alpha\nabla_\alpha\varepsilon+(\varepsilon+P)\nabla_\alpha u^\alpha\right),\qquad \mathcal{Q}^\mu=\tau_Q(\varepsilon+P)u^\alpha\nabla_\alpha u^\mu+\beta_\varepsilon\Delta^{\mu\nu}\nabla_\nu\varepsilon,
$$

where $\eta,\zeta\ge 0$ are the shear and bulk viscosities and $\tau_\varepsilon,\tau_P,\tau_Q,\beta_\varepsilon$ are further transport coefficients, functions of $\varepsilon$. The equations of motion are $\nabla_\mu T^{\mu\nu}=0$, either on a fixed globally hyperbolic background or coupled to $R_{\mu\nu}-\frac12Rg_{\mu\nu}=8\pi T_{\mu\nu}$.

**Theorem (Bemfica–Disconzi–Noronha 2018–2022).** Assume the transport coefficients satisfy the explicit algebraic inequalities of Bemfica–Disconzi–Noronha (2019). Then: (a) the system is causal in the full nonlinear regime: its characteristic hypersurfaces are non-timelike with respect to $g$, so solutions propagate within the light cones of $g$, for arbitrary states and without symmetry assumptions; (b) the Cauchy problem, with or without coupling to Einstein's equations in harmonic gauge, is locally well posed, with the domain-of-dependence property: for Gevrey-class data in the conformal case (2018) and the general barotropic case (2019), and in suitable Sobolev spaces for the strongly hyperbolic formulation, including a conserved particle current (2022); (c) under further explicit inequalities, the constant equilibrium states in Minkowski space are linearly stable.

## Depends on

- [Einstein equation with matter](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)
- [Contracted Bianchi identity and conservation](../../physical-cosmology/general-relativity-foundations/contracted-bianchi-conservation.md)

## Proof depends on

- [Choquet-Bruhat local well-posedness of the Einstein equations](../causal-hierarchy-and-einstein-cauchy-problem/choquet-bruhat-local-well-posedness.md)
- [Lorentzian causal hierarchy](../causal-hierarchy-and-einstein-cauchy-problem/lorentzian-causal-hierarchy.md)

## Expansion

(1) Define the general first-order constitutive relations in an arbitrary hydrodynamic frame and show why the Landau and Eckart frames lead to acausal, unstable equations; (2) write $\nabla_\mu T^{\mu\nu}=0$ as a second-order quasilinear system for $(\varepsilon,u)$ and compute its principal symbol; (3) compute the characteristic determinant and show that, under the stated inequalities, all characteristic speeds are real and at most $1$, which is nonlinear causality; (4) prove that the system is diagonalizable or of Leray–Ohya type, giving local existence and uniqueness in Gevrey classes, and, for the strongly hyperbolic formulation, in Sobolev spaces; (5) couple to Einstein's equations in harmonic gauge and propagate the gauge condition; (6) linearize about global equilibrium in Minkowski space and prove that all modes decay under the stability inequalities.

## Sources

- F. S. Bemfica, M. M. Disconzi and J. Noronha, Causality and existence of solutions of relativistic viscous fluid dynamics with gravity, Physical Review D 98 (2018), 104064, doi:10.1103/PhysRevD.98.104064.
- F. S. Bemfica, M. M. Disconzi and J. Noronha, Nonlinear causality of general first-order relativistic viscous hydrodynamics, Physical Review D 100 (2019), 104020, doi:10.1103/PhysRevD.100.104020.
- F. S. Bemfica, M. M. Disconzi and J. Noronha, First-order general-relativistic viscous fluid dynamics, Physical Review X 12 (2022), 021044, doi:10.1103/PhysRevX.12.021044.
