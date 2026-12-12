# Complex velocity potential for steady two-dimensional irrotational incompressible flow

On a planar domain $D \subseteq \mathbb{C}$, a steady two-dimensional incompressible irrotational velocity field $(u, v)$ is locally encoded by a holomorphic complex potential $w(z) = \phi(x, y) + i\psi(x, y)$ whose complex derivative is $w'(z) = u - iv$.

Let $D \subseteq \mathbb{C} \cong \mathbb{R}^2$ be a nonempty open connected set, and let $(u, v) \in C^1(D;\mathbb{R}^2)$ be a steady two-dimensional velocity field satisfying **incompressibility** and **irrotationality**:

$$
\frac{\partial u}{\partial x} + \frac{\partial v}{\partial y} = 0, \qquad \frac{\partial v}{\partial x} - \frac{\partial u}{\partial y} = 0 \qquad \text{on } D.
$$

Spatial derivatives are ordinary ambient real derivatives in the coordinate directions $1$ and $i$.

**1. Complex velocity.** The complex-valued function $W(z) = u(x, y) - i v(x, y)$ ($z = x + iy \in D$) satisfies the Cauchy–Riemann equations and is therefore holomorphic on $D$.

**2. Complex potential.** Whenever $D$ is simply connected (or locally on any disk of positive radius contained in $D$), there exists a holomorphic **complex velocity potential** $w : D \to \mathbb{C}$, or on that disk, unique up to an additive complex constant on the relevant connected domain, such that $w'(z) = W(z) = u - iv$. More generally, any two primitives on any nonempty open connected subdomain $S \subseteq D$ differ there by a complex constant, and adding a complex constant preserves the primitive property. Writing $w(x + iy) = \phi(x, y) + i\psi(x, y)$ with real harmonic functions $\phi, \psi$, the Cauchy–Riemann identities yield

$$
u = \frac{\partial\phi}{\partial x} = \frac{\partial\psi}{\partial y}, \qquad v = \frac{\partial\phi}{\partial y} = -\frac{\partial\psi}{\partial x}, \qquad \Delta\phi = \Delta\psi = 0.
$$

These component identities and harmonicity hold for every primitive on every such subdomain $S$.

At nonstagnation points, where $W(z) \ne 0$, tangent directions to level curves of the **velocity potential** $\phi$ are orthogonal to tangent directions to level curves of the **stream function** $\psi$, and every $C^1$ curve along which $\psi$ is constant is tangent to $(u, v)$ (a streamline) at its nonstagnation points. Precisely, for a curve $\gamma:(a,b)\to S$ with $a<b$ and constant $\psi\circ\gamma$, its tangent satisfies $\gamma'(t)=s(u(\gamma(t))+iv(\gamma(t)))$ for some real $s$ whenever $W(\gamma(t))\ne0$.

For every $C^1$ loop $\gamma:[0,1]\to D$ with $\gamma(0)=\gamma(1)$, oriented by increasing parameter, let $\Gamma=\oint_\gamma(u\,dx+v\,dy)$ and $Q=\oint_\gamma(u\,dy-v\,dx)$. A continuation is a function $F$ that agrees locally along $\gamma$ with holomorphic primitives of $W$ on disks contained in $D$. There exists one with $F(0)=0$, and every continuation has increment

$$
F(1)-F(0)=\int_0^1 W(\gamma(t))\gamma'(t)\,dt=\Gamma+iQ.
$$

Loop derivatives are taken within $[0,1]$, including one-sided endpoint derivatives. A nonzero period prevents a globally single-valued holomorphic potential. If $Q=0$, the period equals $\Gamma$; if $u(\gamma(t))\,\mathrm{Im}\,\gamma'(t)-v(\gamma(t))\,\mathrm{Re}\,\gamma'(t)=0$ for all $t\in[0,1]$, then $Q=0$.

## Sources

- G. K. Batchelor, *An Introduction to Fluid Dynamics* (Cambridge University Press, 1967), Chapter 6, pp. 378–420, [Cambridge Core](https://doi.org/10.1017/CBO9780511800955).
- L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, 2nd ed. (Pergamon Press, 1987), Section 10, pp. 26–30.
