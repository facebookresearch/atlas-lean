# Shear, heat and sound modes near equilibrium

Consider a simple compressible Newtonian fluid in $\mathbb R^3$ with isotropic transport, no body forces and no heat sources. Linearise about a uniform, stable equilibrium at rest. Write $\rho>0$, $p>0$, $T>0$ and $s$ for the equilibrium mass density, pressure, absolute temperature and specific entropy. Freeze the transport coefficients at equilibrium: shear viscosity $\eta>0$, bulk viscosity $\zeta\ge 0$ and thermal conductivity $\kappa>0$. For the specific heats per unit mass at fixed pressure and volume, assume $C_p>C_v>0$. Set

$$
\nu=\frac{\eta}{\rho},\qquad D_T=\frac{\kappa}{\rho C_p},\qquad
\gamma=\frac{C_p}{C_v},\qquad b=\frac{4\eta/3+\zeta}{\rho}.
$$

Let $u$ be the velocity perturbation and primes denote perturbations of the thermodynamic variables. Linearising Navier–Stokes–Fourier gives these balances for mass, momentum and entropy:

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

Here $I$ is the three-dimensional identity, $(\nabla u)_{ij}=\partial_{x_j}u_i$ for $1\le i,j\le 3$, and the divergence acts on each row of the stress.

Write $c>0$ for sound speed at fixed entropy, $c_T>0$ for sound speed at fixed temperature and $h$ for the Grüneisen parameter. Assume a differentiable equation of state with the equilibrium relations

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

A mode is a nonzero classical solution with constant complex amplitudes multiplying $\exp(i(\mathbf k\cdot x-\omega t))$. Here $x\in\mathbb R^3$ is position, $t\in\mathbb R$ is time, $i^2=-1$, $\mathbf k\in\mathbb R^3$ has length $k>0$ and $\omega\in\mathbb C$. For longitudinal velocity parallel to $\mathbf k$, put $X=\omega/(ck)$, $L=\gamma D_T k/c$ and $V=bk/c$. Farag's dispersion relation for this system in the rest frame is

$$
X^3+i(L+V)X^2-(1+LV)X-iL/\gamma=0.
$$

**Spectrum.** For every $k>0$, two independent shear polarisations perpendicular to $\mathbf k$ have the exact frequency $\omega_{\rm sh}=-i\nu k^2$.

Fix the equilibrium parameters. For all sufficiently small $k>0$, the longitudinal cubic has three simple roots, giving five independent modes in total: the two shear polarisations, one thermal (entropy) mode and two sound modes. The longitudinal frequencies have the following expansions, derived here from the cubic as $k\downarrow0$:

$$
\begin{aligned}
\omega_{\rm th}&=-iD_T k^2+o(k^2),\\
\omega_\pm&=\pm ck-i\Gamma k^2+o(k^2),\\
\Gamma&=\frac12\left[\frac{4\eta/3+\zeta}{\rho}+(\gamma-1)D_T\right].
\end{aligned}
$$

Here the remainder in each frequency divided by $k^2$ tends to zero. The attenuation is temporal, unlike [spatial attenuation at a prescribed driving frequency](../../../waves-and-acoustics/sound-in-gases/plane-sound-attenuation.md).

## Depends on

- [Heat capacities of a simple compressible system](../../macroscopic-second-law-and-potentials/mayer-heat-capacity-difference-and-compressibility-ratio.md): use the capacities per unit mass.
- [Divergence](../../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/div.md): applied to real and imaginary parts separately.
- [Complex exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md): the convention for oscillation and decay.
- [Little-o notation](../../../../Analysis/asymptotic-analysis/little-o-along-a-filter/eventual-bounds-at-every-positive-scale.md)

## Proof depends on

- [Derivative of the complex exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Chain rule over two normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): differentiate the exponential in each space and time coordinate.
- [Rank–nullity](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md): dimension of the transverse velocity space.
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): follow each simple root of the scaled cubic in real and imaginary coordinates.
- [Taylor expansion with little-o remainder](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-is-little-o-multivariable.md): first order in $k$ for $X$.
- [Degree bound on the root count](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)

## Sources

- G. Farag, [*Beyond ideal gas: a comprehensive analysis of linear wave dynamics in arbitrary compressible fluids*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/5D787ED1DD6FBAAE9EF1944DA8FC0533/S0022112025106836a.pdf/beyond_ideal_gas_a_comprehensive_analysis_of_linear_wave_dynamics_in_arbitrary_compressible_fluids.pdf), *J. Fluid Mech.* **1020** (2025), A43, §§2–3, (2.1)–(2.7), (2.9), (3.1)–(3.5), (3.8)–(3.15) and (3.16), pp. 3–9 (balances, closure and scaling); §§4–5, (4.2), (4.8), (5.3)–(5.5), pp. 9–11 (transverse diffusion and exact cubic); §6, (6.3)–(6.4), pp. 22–23 (leading speeds and damping times). Here $h$ denotes Farag's $\Gamma$, $L=\Lambda$, $V=2B\Pi$ and $1/\gamma=1-\Theta$. The complex frequency expansions with little-o remainders are derived here, not attributed to (6.4).
- J. F. Camacho and R. F. Rodríguez, [*Equilibrium and Nonequilibrium Hydrodynamic Modes of a Nematic Liquid Crystal*](https://cdn.intechopen.com/pdfs/64948.pdf), in *Non-Equilibrium Particle Dynamics*, IntechOpen (2019), §§5–5.1, pp. 8–9, and §6.2, (17)–(19) and (22)–(23), pp. 13–15: comparison of coefficients only, using the isotropic equilibrium limit with no gravity or temperature gradient. Their decay variable is $i\omega$; $D_T$ and $\Gamma$ here are their $\chi$ and $\Gamma^0$.
