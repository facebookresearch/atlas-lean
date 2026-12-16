# Bondi spherical transonic accretion

Steady, spherically symmetric accretion of a polytropic gas onto a point mass is governed by a constant mass flux and a Bernoulli constant. Bondi showed that the solutions form a one-parameter family indexed by the accretion rate, that a solution starting from rest at infinity and reaching the centre supersonically must cross a single sonic point, and that this transonic solution fixes a unique critical accretion rate.

Setting: Newtonian gravity of a point mass $M>0$ at the origin; a perfect fluid with polytropic equation of state $P = K\rho^{\gamma}$, $K>0$, $1< \gamma<5/3$, adiabatic sound speed $c^2 = \gamma P/\rho$; steady radial inflow with velocity $v(r) \le 0$ and density $\rho(r)>0$ on $0< r< \infty$, with $\rho \to \rho_\infty$, $c \to c_\infty$ and $v \to 0$ as $r\to\infty$. Self-gravity, viscosity, magnetic fields and radiation are neglected; $G$ is Newton's constant and all quantities are in any coherent unit system.

**Theorem (Bondi 1952).** Smooth steady solutions satisfy

$$
4\pi r^2 \rho\,|v| = \dot M, \qquad \frac{v^2}{2} + \frac{c^2}{\gamma-1} - \frac{GM}{r} = \frac{c_\infty^2}{\gamma-1},
$$

with a constant accretion rate $\dot M \ge 0$. Write $\dot M = 4\pi\lambda\,(GM)^2\rho_\infty c_\infty^{-3}$ and

$$
\lambda_s = \frac{1}{4}\left(\frac{2}{5-3\gamma}\right)^{\frac{5-3\gamma}{2(\gamma-1)}}.
$$

1. If $\lambda > \lambda_s$, no solution is defined and single-valued on all of $0< r< \infty$.
2. If $0< \lambda< \lambda_s$, every solution is subsonic ($v^2< c^2$) everywhere or supersonic everywhere.
3. If $\lambda = \lambda_s$, exactly two solution branches cross the sonic point, exactly one of them has $v \to 0$ as $r \to \infty$ and is supersonic for $r< r_s$, and along it

    $$
    r_s = \frac{GM}{2c_s^2}, \qquad c_s^2 = \frac{2}{5-3\gamma}\,c_\infty^2, \qquad \dot M = \pi (GM)^2 \rho_\infty c_\infty^{-3}\left(\frac{2}{5-3\gamma}\right)^{\frac{5-3\gamma}{2(\gamma-1)}}.
    $$

## Depends on

- [Bernoulli's theorem along a streamline](../../fluid-mechanics/bernoulli-s-theorem-along-a-streamline/bernoulli-along-streamline.md)

## Proof depends on

- [Bernoulli's theorem along a streamline](../../fluid-mechanics/bernoulli-s-theorem-along-a-streamline/bernoulli-along-streamline.md)

## Expansion

1. Define the steady spherically symmetric Euler system with polytropic closure and derive the mass-flux and Bernoulli integrals.
2. Eliminate $\rho$ to obtain the critical-point equation below and prove that a smooth crossing of $v^2 = c^2$ forces $r = GM/(2c^2)$:

    $$
    \left(v - \frac{c^2}{v}\right)\frac{dv}{dr} = \frac{2c^2}{r} - \frac{GM}{r^2}.
    $$

3. Evaluate the Bernoulli integral at the sonic point to obtain $c_s^2 = 2c_\infty^2/(5-3\gamma)$, then $\rho_s = \rho_\infty (c_s/c_\infty)^{2/(\gamma-1)}$ and $\dot M = 4\pi r_s^2\rho_s c_s$.
4. Rewrite the integrals as a level-set problem for dimensionless Mach number and radius, and classify the level sets by comparing $\lambda$ with its value at the saddle point.
5. Show that the sonic point is a saddle of the associated planar autonomous system, so exactly two analytic branches pass through it, and select the branch with $v\to 0$ at infinity.

## Sources

- H. Bondi, "On spherically symmetrical accretion", Monthly Notices of the Royal Astronomical Society 112 (1952), 195–204, doi:10.1093/mnras/112.2.195. The integrals, the sonic-point analysis and the critical accretion rate.
