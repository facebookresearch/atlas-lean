# Regular wave for a Coulomb centre

Let $m,\hbar,k>0$, $\kappa\in\mathbb R\setminus\{0\}$, $E=\hbar^2 k^2/(2m)$ and $\eta=m\kappa/(\hbar^2 k)$. With $r=\sqrt{x^2+y^2+z^2}$ and the incident direction along the positive $z$ axis, the stationary equation

$$
-\frac{\hbar^2}{2m}\Delta\psi+\frac{\kappa}{r}\psi=E\psi\qquad(r>0)
$$

has the following solution, regular at the origin in the sense of a finite continuous extension:

$$
\psi(x,y,z)=e^{ikz}e^{-\pi\eta/2}\Gamma(1+i\eta)\,{}_1F_1(-i\eta;1;ik(r-z)).
$$

Here $\Delta$ is the sum of the three second coordinate derivatives, $\Gamma$ is Euler's gamma function and ${}_1F_1$ is the complex confluent hypergeometric function. The incident branch has unit leading amplitude at each fixed polar angle $0<\theta<\pi$.

## Depends on

- [Generalized hypergeometric function](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-value.md)

## Proof depends on

- [Kummer equation for the complex hypergeometric series](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/kummer-equation-for-the-complex-hypergeometric-series.md)
- [Two branches of Kummer asymptotics on the positive imaginary axis](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/two-branches-of-kummer-asymptotics-on-the-positive-imaginary-axis.md): for the incident normalization at $R=k(r-z)\to+\infty$.

## Expansion

Reduce the equation with the parabolic coordinate $r-z$ and the factor $e^{ikz}$, checking the derivatives also on the positive axis away from the origin. Match the resulting ordinary differential equation to Kummer's equation and check the extension at zero. The large-distance normalization is read from the incident branch.

## Sources

- M. C. Li, [*Spheroidal analysis of Coulomb scattering*](https://vtechworks.lib.vt.edu/server/api/core/bitstreams/558c3697-5405-47b2-9b4b-f0aa1d4ea41a/content#page=6), *J. Math. Phys.* 15 (1974), §2, (2.2)–(2.4) and (2.8), pp. 570–571, for the equation and $A=2\eta$; §4, (4.1), the text below (4.3) and (4.4), p. 574, for the solution, regularity and normalization. The common unit-flux factor $v^{-1/2}$ is removed, where $v$ is the incident speed.
- Historical credit: W. Gordon, [*Über den Stoß zweier Punktladungen nach der Wellenmechanik*](https://doi.org/10.1007/BF01351302), *Z. Phys.* 48 (1928), pp. 180–191 (not read; unverified).
