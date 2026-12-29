# Surface mode of a plane-parallel atmosphere

Let $z<0$ measure height below a free surface at $z=0$. A static, nonmagnetic atmosphere has positive smooth pressure $p(z)$ and density $\rho(z)$ with $p'=-\rho g$, where $g>0$ is constant and primes denote height derivatives. Assume $p$ tends to zero at the surface. Take a positive adiabatic exponent $\Gamma_1$ and neglect rotation and the perturbation of the gravitational potential.

Use the factor $e^{i(\mathbf k\cdot x_h-\omega t)}$ for horizontal position $x_h\in\mathbb R^2$ and time $t$, with $\mathbf k\in\mathbb R^2$, $k=|\mathbf k|>0$ and $\omega\in\mathbb C\setminus\{0\}$. Write $X(z)\in\mathbb C^2$ and $Z(z)\in\mathbb C$ for the horizontal and vertical displacement amplitudes. With $D=i\mathbf k\cdot X+Z'$ the displacement divergence, the linear adiabatic equations for these amplitudes and the Eulerian pressure and density amplitudes $P,Q$ are

$$
\begin{aligned}
-\rho\omega^2 X&=-i\mathbf k P, & -\rho\omega^2 Z&=-gQ-P',\\
Q&=-\rho' Z-\rho D, & P&=-p' Z-\Gamma_1 pD.
\end{aligned}
$$

**Theorem.** Among nonzero solutions with $D=0$, vanishing Lagrangian pressure perturbation $P+p' Z$ at the surface (in the limit from below), and displacement tending to zero as $z\to-\infty$, the surface mode is exactly

$$
\omega^2=gk,\qquad Z=Ae^{kz},\qquad X=i\frac{\mathbf k}{k}Z,
\qquad P=\rho g Z,\qquad Q=-\rho'Z,
$$

where $A$ is an arbitrary nonzero complex constant.

## Depends on

- [Lagrangian displacement](lagrangian-displacement.md) — the pressure and density variations.
- [Divergence of a vector field](../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md) — the incompressibility condition on the displacement.
- [Complex exponential in real coordinates](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md) — the horizontal wave factor.

## Proof depends on

- [Product rule](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md) — differentiation of the pressure amplitude.
- [Derivative of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md) — the exponential height dependence.
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) — constancy for real components with zero derivative.
- [Decaying exponential](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md) — decay at large depth.

## Sources

- [G. I. Ogilvie, *Astrophysical fluid dynamics*, J. Plasma Phys. 82 (2016), 205820301, accepted manuscript, §10.7 (10.54)–(10.58) and §11.4 (11.39), (11.43)–(11.45), (11.47)–(11.52) and (11.56)–(11.58), pp. 65–67][ogilvie2016afd].

[ogilvie2016afd]: https://arxiv.org/abs/1604.03835v1
