# A gravitational field flux cancelling gas work

On an open region of $\mathbb R^3$ over an open time interval, let the
density $\rho>0$ and velocity $u$ be jointly $C^1$. Let $\Phi$ be the
potential giving acceleration $-\nabla\Phi$. Assume all partial derivatives
of $\Phi$ through two spatial differentiations and one time differentiation
exist continuously in any order, including the mixed derivatives.
With Newton's constant $G>0$, suppose mass continuity and Poisson's equation
hold pointwise:

$$
\partial_t\rho+\nabla\cdot(\rho u)=0,\qquad \Delta\Phi=4\pi G\rho.
$$

The gravitational field energy density is nonpositive. Its balance with
the gravitational flux is

$$
\partial_t\left(-\frac{|\nabla\Phi|^2}{8\pi G}\right)
+\nabla\cdot\left(\rho u\Phi+\frac{\Phi}{4\pi G}\,\partial_t\nabla\Phi\right)
=\rho u\cdot\nabla\Phi.
$$

Now suppose the same $\rho,u,\Phi$ belong to a classical
[ideal MHD solution for a compressible perfect gas](../ideal-mhd-dynamics.md).
The pressure $p>0$, temperature $T>0$ and magnetic induction $B$ are jointly
$C^1$, with $p=R\rho T$, $R>0$, $\gamma>1$ and $\mu_0>0$. Write
$E=-u\times B$ for the electric field, $e=p/((\gamma-1)\rho)$ for specific
internal energy and $h=e+p/\rho$ for specific enthalpy.

Then the total energy density and flux

$$
\begin{aligned}
\mathcal E&=\rho\left(\frac{|u|^2}{2}+e\right)
  +\frac{|B|^2}{2\mu_0}-\frac{|\nabla\Phi|^2}{8\pi G},\\
F&=\rho u\left(\frac{|u|^2}{2}+h+\Phi\right)
  +\frac{E\times B}{\mu_0}
  +\frac{\Phi}{4\pi G}\,\partial_t\nabla\Phi
\end{aligned}
$$

satisfy the pointwise conservation law

$$
\partial_t\mathcal E+\nabla\cdot F=0.
$$

## Depends on

- [Gravitational coupling of potential and density](euler-poisson-gas.md) for Poisson's equation, not the nonmagnetic momentum equation
- [Ideal MHD balances and electric field](../ideal-mhd-dynamics.md) for the coupled law
- [Spatial divergence](../../../fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-divergence.md)
- [Euclidean cross product](../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md)

## Proof depends on

- [Energy transport of magnetised gas under a potential](energy-transport-of-magnetised-gas-under-a-potential.md)
- [Product rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [The Laplacian in orthonormal coordinates](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/laplacian-as-a-sum-of-second-derivatives/an-orthonormal-basis-trace-formula.md)

## Expansion

Distinguish the transport of potential energy by the mass flux from the
term involving the time derivative of the gravitational field. The two
work terms use the same density, velocity and potential.

## Remarks

The source's claims beyond the statement above.

Mullen, Hanawa and Gammie, §2.1, use $g=-\nabla\Phi$ and internal energy
per unit volume rather than per unit mass in their nonmagnetic balance.

## Sources

The field identity and coupled perfect-gas balance are derived here. The references give the field and energy conventions.

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, §4.2, pp. 20–21, (4.6)–(4.17), for the enthalpy and Poynting conventions and the field-energy term in (4.17) (not read; unverified).
- P. D. Mullen, T. Hanawa and C. F. Gammie, [*An Extension of the Athena++ Framework for Fully Conservative Self-gravitating Hydrodynamics*](https://iopscience.iop.org/article/10.3847/1538-4365/abcfbd/pdf), Astrophys. J. Suppl. Ser. 252 (2021), 30, §2.1, p. 2, (1)–(6), (13)–(16), (19), for the nonmagnetic balance (not read; unverified).
