# Regularity of the Euclidean Schwarzschild metric fixes its period

The Euclidean time of a Schwarzschild black hole of mass $M>0$ has regular period $8\pi M$ in geometric units. Any other positive period leaves a conical point at the horizon.

Let $M>0$ and $\beta>0$. Take the radial Euclidean section of the [Schwarzschild metric](schwarzschild-metric.md) on $r>2M$, with $\tau\in\mathbb R/\beta\mathbb Z$:

$$h_\beta=(1-2M/r)\,d\tau^2+(1-2M/r)^{-1}\,dr^2.$$

1. If $\beta=8\pi M$, adding the point $r=2M$ to this cylinder gives a surface homeomorphic to the plane, across whose centre $h_\beta$ extends smoothly and nondegenerately.
2. Otherwise the completion has a conical point of total angle $\beta/(4M)$; there is no such smooth extension.

The same period makes the four-dimensional section smooth: its spherical factor $r^2 d\Omega^2$ extends across the added two-sphere. Identifying the inverse period with the [Hawking temperature](hawking-temperature-of-a-black-hole.md) requires the thermal-state argument; it is not a conclusion of the geometric theorem.

## Depends on

- [Schwarzschild metric](schwarzschild-metric.md)

## Proof depends on

- [Schwarzschild metric](schwarzschild-metric.md)

## Expansion

With $f(r)=1-2M/r$, $f'(2M)=1/(2M)$ and $\kappa=f'(2M)/2=1/(4M)$. Put $\rho(r)=\int_{2M}^{r}f(s)^{-1/2}\,ds$ and $\theta=2\pi\tau/\beta$; then $h_\beta=d\rho^2+G(\rho)^2d\theta^2$ with $G=\tfrac{\beta}{2\pi}\sqrt{f}$. Since $f=x\,u(x)$ with $x=r-2M$ and $u$ smooth, $u(0)=2\kappa$, the variable $x$ is a smooth even function of $\rho$ vanishing to second order, so $\sqrt f$ is $\rho$ times a smooth even function, with derivative $\kappa$ at $\rho=0$. Such a metric extends smoothly across $\rho=0$ exactly when $G'(0)=1$, that is $\beta=2\pi/\kappa=8\pi M$; otherwise the circles $\rho=\varepsilon$ have length $\kappa\beta\,\varepsilon\,(1+O(\varepsilon^2))$, a cone of total angle $\kappa\beta=\beta/(4M)$. Because $r-2M$ is smooth in $\rho^2$, the spherical factor, nonzero at $2M$, extends too. Carlip gives the same period for the near-horizon form of a general nonextremal horizon. The thermal interpretation through the KMS property is a separate physical input.

## Sources

- G. W. Gibbons and S. W. Hawking, "Action integrals and partition functions in quantum gravity", Physical Review D 15 (1977), 2752–2756. https://doi.org/10.1103/PhysRevD.15.2752
- S. W. Hawking, "Particle creation by black holes", Communications in Mathematical Physics 43 (1975), 199–220. https://doi.org/10.1007/BF02345020
- T. Hartman, [*Lectures on Quantum Gravity and Black Holes*](https://www.hartmanhep.net/topics2015/gravity-lectures.pdf), §§3.2–3.3, Eqs. (3.15)–(3.17): regular polar angle, Schwarzschild imaginary-time period $8\pi M$, and its thermal interpretation.
- S. Carlip, "Black hole thermodynamics", *International Journal of Modern Physics D* 23 (2014), 1430023; arXiv:1410.1486v2, §5.7, Eq. (5.9) and the paragraph after it: the near-horizon form of a nonextremal horizon and the period $2\pi/\kappa$ that avoids a conical singularity. [doi:10.1142/S0218271814300237](https://doi.org/10.1142/S0218271814300237)
- H. S. Reall, [*Black Holes*](http://www.damtp.cam.ac.uk/user/hsr1000/black_holes_lectures_2024.pdf), Part III, Cambridge (2024), §2.13, Eq. (2.40), for the circumference-to-radius obstruction at a conical point.
