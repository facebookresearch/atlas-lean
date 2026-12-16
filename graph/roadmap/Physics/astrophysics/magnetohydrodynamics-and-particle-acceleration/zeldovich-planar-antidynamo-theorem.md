# Zel'dovich's planar antidynamo theorem

A planar incompressible flow, one with no velocity component in a fixed direction, cannot act as a dynamo. The field component along that direction satisfies a source-free advection–diffusion equation and decays; the remaining components then decay as well.

Setting: Cartesian coordinates $(x,y,z)$ on $\mathbb{R}^3$; a smooth, bounded velocity field $u(x,y,t)$, independent of $z$, with bounded derivatives, $\nabla\cdot u = 0$ and $u_z \equiv 0$; constant magnetic diffusivity $\eta>0$; a magnetic field $B$ with finite energy, $\int_{\mathbb{R}^3}|B|^2\,dV < \infty$, obeying

$$
\frac{\partial B}{\partial t} = \nabla\times(u\times B) + \eta\nabla^2 B, \qquad \nabla\cdot B = 0 .
$$

**Theorem (Zel'dovich 1957).** The component $B_z$ satisfies

$$
\frac{\partial B_z}{\partial t} + u\cdot\nabla B_z = \eta\nabla^2 B_z ,
$$

so $\int B_z^2\,dV$ is nonincreasing and $B_z \to 0$; consequently $\int |B|^2\,dV \to 0$ as $t\to\infty$. No planar incompressible flow maintains a magnetic field.

## Depends on

None.

## Proof depends on

None.

## Expansion

1. Expand $\nabla\times(u\times B) = (B\cdot\nabla)u - (u\cdot\nabla)B$ using $\nabla\cdot u = \nabla\cdot B = 0$, and use $u_z = 0$ to obtain the equation for $B_z$.
2. Prove the energy identity $\frac{d}{dt}\int B_z^2 = -2\eta\int|\nabla B_z|^2$ and deduce decay of $B_z$ in $L^2$ by a Nash-type inequality.
3. Represent the horizontal field as $\nabla\times(A\hat z)$ plus a part determined by $B_z$ through $\nabla_h\cdot B_h = -\partial_z B_z$.
4. Derive an advection–diffusion equation for $A$ forced only by terms involving $B_z$, and conclude decay of $A$ and hence of $B_h$.

## Sources

- Ya. B. Zel'dovich, "The magnetic field in the two-dimensional motion of a conducting turbulent liquid", Soviet Physics JETP 4 (1957), 460–462; Russian original 1956. Original antidynamo argument for planar motions.
- H. K. Moffatt, Magnetic Field Generation in Electrically Conducting Fluids, Cambridge University Press, Cambridge, 1978, ISBN 0-521-21640-0. Chapter on laminar dynamo theory, antidynamo theorems for planar flows.
