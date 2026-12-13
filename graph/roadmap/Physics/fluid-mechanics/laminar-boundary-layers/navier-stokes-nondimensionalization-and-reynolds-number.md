# Nondimensionalization of the incompressible Navier–Stokes equations and Reynolds-number scaling

Rescaling the incompressible Navier–Stokes equations by characteristic length $L$, speed $U$, density $\rho$, and kinematic viscosity $\nu > 0$ isolates the dimensionless Reynolds number $\mathrm{Re} = UL/\nu$, separating inertial and viscous pressure scalings.

**Theorem.** Let $L,U,\rho,\nu>0$, set $\mu=\rho\nu$, and let $\Omega\subseteq\mathbb R^3$ be open, with $\mathbb R^3$ carrying its Euclidean structure. Time ranges over $\mathbb R$. Let $\mathbf u:\mathbb R\times\mathbb R^3\to\mathbb R^3$ and $p,\Phi:\mathbb R\times\mathbb R^3\to\mathbb R$ be jointly $C^2$ on $\mathbb R\times\Omega$; the conservative-force potential $\Phi$ may depend on time. Spatial gradient and Laplacian are Euclidean, divergence is the trace of the spatial derivative, and
\[
A(\mathbf u)(t,\mathbf x)
=\frac{\partial\mathbf u}{\partial t}(t,\mathbf x)
+D_{\mathbf x}\mathbf u(t,\mathbf x)\bigl[\mathbf u(t,\mathbf x)\bigr].
\]
Suppose throughout $\mathbb R\times\Omega$ that
\[
\rho A(\mathbf u)=-\nabla(p+\rho\Phi)+\mu\Delta\mathbf u,
\qquad \nabla\cdot\mathbf u=0.
\]

Define
\[
\mathrm{Re}=\frac{UL}{\nu},\qquad
\Omega^*=\{\mathbf x^*\in\mathbb R^3:L\mathbf x^*\in\Omega\},\qquad
F(t^*,\mathbf x^*)=\left(\frac LU t^*,L\mathbf x^*\right),
\]
and the dimensionless fields, evaluated at corresponding coordinates, by
\[
\mathbf u^*(t^*,\mathbf x^*)=\frac{\mathbf u(F(t^*,\mathbf x^*))}{U},
\]
\[
p^*(t^*,\mathbf x^*)=
\frac{(p+\rho\Phi)(F(t^*,\mathbf x^*))}{\rho U^2},
\qquad
p_v^*(t^*,\mathbf x^*)=
\frac{(p+\rho\Phi)(F(t^*,\mathbf x^*))}{\mu U/L}.
\]
Then $\mu>0$, $\mathrm{Re}=\rho UL/\mu>0$, $\Omega^*$ is open, and all three transformed fields are jointly $C^2$ on $\mathbb R\times\Omega^*$.

**1. Inertial dimensionless form.** At every $t^*\in\mathbb R$ and $\mathbf x^*\in\Omega^*$,
\[
\frac{\partial\mathbf u^*}{\partial t^*}
+(\mathbf u^*\cdot\nabla^*)\mathbf u^*
=-\nabla^*p^*+\frac1{\mathrm{Re}}\Delta^*\mathbf u^*,
\qquad \nabla^*\cdot\mathbf u^*=0.
\]

For any initial velocity $a:\mathbb R^3\to\mathbb R^3$ and Dirichlet velocity $b:\mathbb R\times\mathbb R^3\to\mathbb R^3$ such that
\[
\mathbf u(0,\mathbf x)=a(\mathbf x)\quad(\mathbf x\in\Omega),
\qquad
\mathbf u(t,\mathbf x)=b(t,\mathbf x)
\quad(t\in\mathbb R,\ \mathbf x\in\partial\Omega),
\]
the transformed fields solve the dimensionless initial-boundary-value problem with
\[
a^*(\mathbf x^*)=\frac{a(L\mathbf x^*)}{U},
\qquad
b^*(t^*,\mathbf x^*)=\frac{b(F(t^*,\mathbf x^*))}{U}.
\]
Here $\partial\Omega$ denotes the topological frontier. A dimensionless initial-boundary-value problem with Reynolds parameter $R$, domain $D$, initial data $a$, and Dirichlet data $b$ requires velocity and pressure to be jointly $C^2$ on $\mathbb R\times D$, to satisfy the inertial dimensionless equations with coefficient $R^{-1}$ throughout that domain, and to satisfy the initial condition at time zero on $D$ and the Dirichlet condition on $\mathbb R\times\partial D$.

Thus dimensionless problems for geometrically similar flows with identical dimensionless boundary and initial conditions and equal Reynolds numbers are the same: for any $R_2\in\mathbb R$, $D_2\subseteq\mathbb R^3$, initial data $a_1,a_2:\mathbb R^3\to\mathbb R^3$, and Dirichlet data $b_1,b_2:\mathbb R\times\mathbb R^3\to\mathbb R^3$, if
\[
R_2=\mathrm{Re},\qquad D_2=\Omega^*,\qquad
a_1=a_2\text{ on }\Omega^*,\qquad
b_1=b_2\text{ on }\mathbb R\times\partial\Omega^*,
\]
then every candidate velocity $v:\mathbb R\times\mathbb R^3\to\mathbb R^3$ and pressure $q:\mathbb R\times\mathbb R^3\to\mathbb R$ solves the problem $(\mathrm{Re},\Omega^*,a_1,b_1)$ if and only if it solves $(R_2,D_2,a_2,b_2)$.

**2. Viscous (Stokes) pressure rescaling.** At every corresponding coordinate,
\[
p_v^*=\mathrm{Re}\,p^*.
\]
At every $t^*\in\mathbb R$ and $\mathbf x^*\in\Omega^*$,
\[
\mathrm{Re}\left(
\frac{\partial\mathbf u^*}{\partial t^*}
+(\mathbf u^*\cdot\nabla^*)\mathbf u^*
\right)
=-\nabla^*p_v^*+\Delta^*\mathbf u^*,
\qquad \nabla^*\cdot\mathbf u^*=0.
\]

## Context

Core undergraduate-to-graduate scaling principle of viscous fluid mechanics, explaining why $\mathrm{Re} \gg 1$ makes the viscous term a singular perturbation confined to thin boundary layers while $\mathrm{Re} \ll 1$ yields Stokes flow.

The physical similarity principle (Reynolds dynamic similarity) reads this as saying that such flows share the same dimensionless velocity and pressure fields; that needs a class in which the problem has at most one solution.

## Expansion

Apply the chain rule $\nabla = L^{-1}\nabla^*$, $\partial_t = (U/L)\partial_{t^*}$, and $\Delta = L^{-2}\Delta^*$ to the dimensional momentum and continuity equations, dividing by $\rho U^2 / L$ for part 1 and by $\mu U / L^2$ for part 2.

Statement prerequisites:

- [Number of independent dimensionless groups](../../quantities-and-measurement/quantity-calculus-and-dimensionless-groups/finrank-ker-mul-vec-lin.md)

## Sources

- G. K. Batchelor, *An Introduction to Fluid Dynamics* (Cambridge University Press, 1967), Section 4.7, pp. 211–216, [Cambridge Core](https://doi.org/10.1017/CBO9780511800955).
- D. Tong, *Fluid Mechanics* (University of Cambridge lecture notes), Chapter 3, Section 3.3.1, eq. (3.17), [lecture notes PDF](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf).
