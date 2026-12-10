# The luminosity distance to second order in redshift

In any Friedmann–Lemaître–Robertson–Walker spacetime, the luminosity distance of a source at small redshift $z$ is $d_L = (c/H_0)\big(z + \tfrac12(1 - q_0)z^2 + O(z^3)\big)$; spatial curvature first enters at order $z^3$.

Let $c > 0$, let $a$ be a positive scale factor of class $C^3$ on an open interval containing $t_0$, with Hubble constant $H_0 = \dot a(t_0)/a(t_0) > 0$ and deceleration parameter $q_0 = -\ddot a(t_0)\, a(t_0)/\dot a(t_0)^2$, and let the metric be $-c^2 dt^2 + a(t)^2\big(d\chi^2 + S_K(\chi)^2\, d\Omega^2\big)$ with curvature constant $K \in \mathbb R$ and $S_K(\chi) = \sin(\sqrt K\chi)/\sqrt K$, $\chi$, or $\sinh(\sqrt{-K}\chi)/\sqrt{-K}$ for $K > 0$, $K = 0$, $K < 0$. For an emission time $t_e < t_0$ close to $t_0$ put

$$\chi(t_e) = \int_{t_e}^{t_0} \frac{c\, dt}{a(t)}, \qquad 1 + z = \frac{a(t_0)}{a(t_e)}, \qquad d_L = (1 + z)\, a(t_0)\, S_K(\chi(t_e)),$$

the comoving distance of a radial light ray, its redshift, and the luminosity distance. Then $z \to 0^+$ as $t_e \to t_0^-$, $z$ is a strictly decreasing function of $t_e$ near $t_0$, and in terms of $z$

$$d_L = \frac{c}{H_0}\Big(z + \frac{1 - q_0}{2}\, z^2\Big) + O(z^3) \qquad (z \to 0^+).$$

Refining this, with the jerk parameter $j_0 = \dddot a(t_0)\, a(t_0)^2/\dot a(t_0)^3$,

$$d_L = \frac{c}{H_0}\Big(z + \frac{1 - q_0}{2}\, z^2 - \frac{1 - q_0 - 3q_0^2 + j_0 + K c^2/(H_0^2 a(t_0)^2)}{6}\, z^3\Big) + o(z^3) \qquad (z \to 0^+),$$

the source's Eq. (46) to this order, so the coefficient of $z^3$ depends on $j_0$ and on $K c^2/(H_0^2 a(t_0)^2)$.

## Expansion

Expand $a(t_e)/a(t_0) = 1 - H_0 s - \tfrac12 q_0 H_0^2 s^2 + O(s^3)$ in $s = t_0 - t_e$, so $z = H_0 s + (1 + \tfrac12 q_0) H_0^2 s^2 + O(s^3)$, which inverts to $H_0 s = z - (1 + \tfrac12 q_0) z^2 + O(z^3)$. Likewise $a(t_0)\chi = c s + \tfrac12 c H_0 s^2 + O(s^3)$, hence $a(t_0)\chi = (c/H_0)\big(z - \tfrac12(1 + q_0)z^2\big) + O(z^3)$. Since $S_K(\chi) = \chi + O(\chi^3)$, multiplying by $1 + z$ gives the result. The source carries the series to fourth order in its Eq. (46).

## Sources

- M. Visser, *Jerk, snap and the cosmological equation of state*, Classical and Quantum Gravity 21 (2004) 2603–2616; equation numbers as in [arXiv:gr-qc/0309109v4](https://arxiv.org/abs/gr-qc/0309109v4), Section 4, Eqs. (31)–(46).
