# Plane-wave equations for a compressible fluid at rest

Consider a simple compressible Newtonian fluid in $\mathbb R^3$ with
isotropic transport, no body forces and no heat sources. Linearize about
a uniform, stable equilibrium at rest. Write $\rho > 0$, $p > 0$, $T > 0$
and $s$ for the equilibrium mass density, pressure, absolute temperature
and specific entropy. Freeze the shear viscosity $\eta > 0$, bulk viscosity
$\zeta\ge 0$ and thermal conductivity $\kappa > 0$ at equilibrium. For the
specific heats per unit mass at fixed pressure and volume assume
$C_p > C_v > 0$. Set

$$
\nu=\frac{\eta}{\rho},\qquad D_T=\frac{\kappa}{\rho C_p},\qquad
\gamma=\frac{C_p}{C_v},\qquad b=\frac{4\eta/3+\zeta}{\rho}.
$$

Let $u$ be the velocity perturbation and use primes for thermodynamic
perturbations. The linearized Navier–Stokes–Fourier balances of mass,
momentum and entropy are

$$
\begin{aligned}
\partial_t\rho'&=-\rho\nabla\cdot u,\\
\rho\,\partial_t u&=-\nabla p'+\nabla\cdot\sigma',\\
\rho T\,\partial_t s'&=-\nabla\cdot q'.
\end{aligned}
$$

The viscous stress $\sigma'$ and heat flux $q'$ obey

$$
\sigma'=\eta\big(\nabla u+(\nabla u)^\top\big)
       +\left(\zeta-\frac{2\eta}{3}\right)(\nabla\cdot u)I,
\qquad q'=-\kappa\nabla T'.
$$

Here $I$ is the three-dimensional identity, $(\nabla u)_{ij}=\partial_{x_j}u_i$
for $1\le i,j\le 3$, and the divergence acts on each row of the stress.
Apply real differential operators to real and imaginary parts separately.

Let $c > 0$ and $c_T > 0$ be the sound speeds at fixed entropy and fixed
temperature, respectively, and $h$ the Grüneisen parameter. Assume a
differentiable equation of state with the equilibrium relations

$$
c^2=\left(\frac{\partial p}{\partial\rho}\right)_s,\qquad
c_T^2=\left(\frac{\partial p}{\partial\rho}\right)_T=\frac{c^2}{\gamma},\qquad
h=\frac{\rho}{T}\left(\frac{\partial T}{\partial\rho}\right)_s,\qquad
\frac{h^2 C_v T}{c^2}=1-\frac1\gamma.
$$

Use the thermodynamic closure

$$
p'=c^2\rho'+\rho T h\,s',\qquad
\frac{T'}{T}=\frac{h}{\rho c^2}p'+\frac{s'}{C_p}.
$$

A mode is a nonzero classical solution with constant complex amplitudes
multiplying $\exp(i(\mathbf k\cdot x-\omega t))$. Here $i^2=-1$,
$x\in\mathbb R^3$, $t\in\mathbb R$, $\omega\in\mathbb C$ and
$\mathbf k\in\mathbb R^3$ has length $k > 0$. Write $n=\mathbf k/k$
and denote amplitudes by hats. Define

$$
a=\frac{\widehat{\rho'}}{\rho},\qquad
w=\frac{n\cdot\widehat u}{c},\qquad
v=\frac{\widehat u}{c}-wn,\qquad
e=\frac{Th}{c^2}\widehat{s'}.
$$

The dot product with $n$ extends complex linearly. Put
$X=\omega/(ck)$, $L=\gamma D_T k/c$ and $V=bk/c$.

For fixed $\mathbf k$ and $\omega$, the constitutive laws and closure
determine the other amplitudes. Modes correspond bijectively to nonzero tuples
$(v,a,w,e)\in\mathbb C^3\times\mathbb C^3$ satisfying

$$
\begin{aligned}
n\cdot v&=0, &(\omega+i\nu k^2)v&=0,\\
Xa&=w, &Xw&=a+e-iVw,\\
Xe&=-iL\bigl((1-1/\gamma)a+e\bigr).
\end{aligned}
$$

## Depends on

- [Heat capacities of a simple compressible system](../../macroscopic-second-law-and-potentials/mayer-heat-capacity-difference-and-compressibility-ratio.md) with capacities per unit mass.
- [Divergence](../../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/div.md)
- [Complex exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)

## Proof depends on

- [Derivative of the complex exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Chain rule over two normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Expansion

Check the spatial and temporal derivative signs, the two projections of
the viscous force and the entropy equation. Verify that the hypotheses
allow recovery of every amplitude, including the entropy perturbation,
from the scaled variables.

## Sources

See the [fluid model and scaling conventions](README.md#sources).
The equivalence in these amplitude coordinates is derived here.
