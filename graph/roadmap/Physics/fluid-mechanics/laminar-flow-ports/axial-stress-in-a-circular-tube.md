# Shear stress from axial momentum balance in a circular tube

Let $R>0$ be the tube radius and $G>0$ the pressure drop per unit length.
In Cartesian coordinates $(x,y,z)$ put $r=\sqrt{x^2+y^2}$. On $0<r<R$
consider a steady velocity $V=(0,0,u(r))$ and pressure $p=p_0-Gz$,
where $u$ is differentiable on $(0,R)$ and $p_0$ is real. Let the axial
row of the Cauchy stress $\sigma$ be

$$
(\sigma_{zx},\sigma_{zy},\sigma_{zz})
=\left(-\tau(r)\frac{x}{r},-\tau(r)\frac{y}{r},-p\right).
$$

Here $\tau\colon(0,R)\to\mathbb R$ is differentiable and bounded near
the axis. A positive $\tau$ gives a negative axial traction on a cylinder
with outward radial normal.

For constant density $\rho>0$ and zero axial body force, the axial
equation of motion

$$
\rho(V\cdot\nabla)V_z
=\partial_x\sigma_{zx}+\partial_y\sigma_{zy}+\partial_z\sigma_{zz}
$$

holds throughout $0<r<R$ if and only if

$$
\tau(r)=\frac{Gr}{2}\qquad(0<r<R).
$$

Equivalently, the pressure force $\pi r^2 GL$ on the ends of every
coaxial cylinder of radius $0<r<R$ and length $L>0$ balances the
resisting shear force $2\pi rL\,\tau(r)$ on its side.

## Depends on

- [Material momentum equation and stress convention](../reynolds-transport-theorem/conservative-momentum-balance-with-variable-density.md)
- [Pressure with constant axial gradient](pipe-poiseuille-pressure.md)
- [Cauchy traction](../../elasticity-and-structures/linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/traction.md)
- [Row-wise stress divergence](../../elasticity-and-structures/elasticity-boundary-value-problems/the-weak-bar-problem-and-virtual-work-on-a-box/stress-divergence.md)
- [Coordinate derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)

## Proof depends on

- [Product rule in coordinates](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Product rule for real functions](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Expansion

A good expansion derives the momentum balance $\tau(r)=Gr/2$ from the equations of motion of a steady axial flow.

Check the signs of both transverse stress derivatives and of the
end forces. Justify how boundedness near the axis excludes a term
proportional to $1/r$.

## Sources

- The form given here and its proof are derived here.
