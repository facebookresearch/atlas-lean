# Newtonian derivation of the Friedmann equation

A uniformly expanding ball of pressureless dust under Newtonian gravity obeys exactly the Friedmann equation $(\dot a/a)^2 = 8\pi G\rho/3 - k/a^2$ for its scale factor, with the curvature constant $k$ given by minus twice the energy per unit mass of a comoving shell, rescaled.

Let $G > 0$. Consider a ball of positive-density pressureless matter with conserved mass in each comoving shell, whose particles move radially as $r(t) = a(t)\, r_0$ for $r_0 \in [0, R_0]$, where $a \colon I \to (0, \infty)$ is $C^2$ on an open interval $I$, so the velocity field is $v = H(t)\, r$ with $H = \dot a / a$. Suppose the density $\rho(t)$ is uniform in the ball and each particle moves under the Newtonian gravitational field of the ball alone, which at radius $r$ inside is $-G\, \mathcal{M}(r)/r^2$ in the radial direction, $\mathcal{M}(r) = \tfrac{4\pi}{3}\rho\, r^3$ being the mass inside radius $r$.

1. Mass conservation gives $\rho(t)\, a(t)^3 = \rho(t_*)\, a(t_*)^3$ for all $t, t_* \in I$.
2. The equation of motion of every particle is equivalent to $\ddot a = -\dfrac{4\pi G}{3}\, \rho\, a$.
3. For a particle with $r_0 > 0$, the energy per unit mass $\mathcal{E}(r_0) = \tfrac12 \dot r^2 - G\mathcal{M}(r)/r$ is constant in time and equals $\mathcal{E}(r_0) = -\tfrac12 k\, r_0^2$ for a constant $k$ independent of $r_0$. Equivalently,

    $$
    \Big(\frac{\dot a}{a}\Big)^2 = \frac{8\pi G}{3}\, \rho - \frac{k}{a^2} .
    $$

4. Take the maximal time interval on which the dust solution has $a>0$, and set $C=8\pi G\rho a^3/3>0$. If $k=0$ on the expanding branch, then $a(t)=a_1(t-t_0)^{2/3}$ for $t>t_0$, and $H=2/(3(t-t_0))$. If $k<0$ and $\dot a>0$ at one time, the positive solution exists for every later time and expands without bound. If $k>0$ and the ball is initially expanding, it reaches $a_{\max}=C/k$ in finite time, then recollapses to $a=0$ at the finite future endpoint.

The equation agrees with the first-order Friedmann equation of a homogeneous, isotropic relativistic model filled with dust, with $k$ the spatial curvature constant; the Newtonian derivation reproduces it but cannot determine the spatial geometry.

## Depends on

None.

## Proof depends on

- [Newton's shell theorem](../../classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md): decomposing the ball into concentric shells gives the field $-G\mathcal{M}(r)\, r/r^3$ at radius $r$ that part 2 uses

## Expansion

Part 1: the mass inside the comoving radius $a r_0$ is $\tfrac{4\pi}{3}\rho a^3 r_0^3$ and particles do not cross comoving shells. Part 2: $\ddot r = \ddot a\, r_0 = -G \tfrac{4\pi}{3}\rho a^3 r_0^3 / (a r_0)^2$. Part 3: multiply part 2 by $\dot a$ and use part 1 to integrate, $\tfrac12 \dot a^2 - \tfrac{4\pi G}{3}\rho a^2 = \text{const} = -k/2$; multiplying by $r_0^2$ gives $\mathcal{E}$. Part 4 integrates $\dot a^2 = C/a$ with $C = \tfrac{8\pi G}{3}\rho a^3$ positive and constant. For $k\ne0$, the duration of the expanding branch is obtained by integrating $da/\sqrt{C/a-k}$. For $k<0$ its integral to infinity diverges. For $k>0$ its integral to $C/k$ is finite, $\ddot a=-C/(2a^2)<0$ there, and the contracting branch reaches zero in finite time. Subgoals: mass conservation for a comoving flow, the shell theorem for a uniform ball, and the energy integral.

## Sources

- David Tong, *Cosmology*, [lecture notes](https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmo.pdf), University of Cambridge, §1.2.3, Eqs. (1.43)–(1.44): the energy integral of a particle in a uniform expanding ball and the resulting equation with $C = -2E/|x_0|^2$ (Tong's $\rho$ is an energy density, so $c = 1$ here).
- E. A. Milne, "A Newtonian Expanding Universe", *The Quarterly Journal of Mathematics* os-5 (1934), 64–72. [doi:10.1093/qmath/os-5.1.64](https://doi.org/10.1093/qmath/os-5.1.64)
- W. H. McCrea and E. A. Milne, "Newtonian Universes and the Curvature of Space", *The Quarterly Journal of Mathematics* os-5 (1934), 73–80. [doi:10.1093/qmath/os-5.1.73](https://doi.org/10.1093/qmath/os-5.1.73)
- L. Susskind, The Theoretical Minimum, Cosmology (Winter 2013), lecture 1, "The expanding (Newtonian) universe", and lecture 2, "Matter and radiation dominated universes". [lecture page](https://theoreticalminimum.com/courses/cosmology/2013/winter/lecture-1)
