# Orbital decay of an eccentric binary by gravitational radiation

If the orbit-averaged energy and angular-momentum losses of the Peters–Mathews formulas drive a slowly varying Keplerian ellipse, its semimajor axis, eccentricity and period evolve by explicit equations. The orbit circularizes along $a \propto e^{12/19}(1 + \tfrac{121}{304}e^2)^{870/2299}/(1 - e^2)$, and the period shrinks at $\dot P_b \propto -f(e)\, P_b^{-5/3}$.

Let $G, c > 0$, $m_1, m_2 > 0$, $M = m_1 + m_2$, $\mu = m_1 m_2 / M$, and let $f(e)$ be the Peters–Mathews factor of [gravitational radiation from an eccentric Keplerian binary](eccentric-binary-gravitational-radiation.md). The *adiabatic eccentric model* is a pair of $C^1$ functions $a(t) > 0$ and $e(t) \in [0, 1)$ on an interval such that, at each time, the orbital energy $E = -G\mu M/(2a)$ and angular momentum $L = \mu\sqrt{GMa(1 - e^2)}$ change at the orbit-averaged rates of that page. Then:

1. The semimajor axis and eccentricity obey

    $$
    \frac{da}{dt} = -\frac{64}{5} \frac{G^3 \mu M^2}{c^5 a^3}\, f(e), \qquad \frac{de}{dt} = -\frac{304}{15} \frac{G^3 \mu M^2}{c^5 a^4}\, \frac{e\,\big(1 + \frac{121}{304} e^2\big)}{(1 - e^2)^{5/2}} .
    $$

2. $e = 0$ is invariant, and if $e(t_0) > 0$ then $e$ is strictly decreasing. Along every solution with $e > 0$ there is a constant $C > 0$ with

    $$
    a = C\, \frac{e^{12/19}}{1 - e^2} \Big(1 + \frac{121}{304} e^2\Big)^{870/2299} .
    $$

3. The orbital period $P_b = 2\pi\sqrt{a^3/(GM)}$ obeys

    $$
    \dot P_b = -\frac{192\pi}{5} \Big(\frac{G}{c^3}\Big)^{5/3} \Big(\frac{P_b}{2\pi}\Big)^{-5/3} f(e)\, \frac{m_1 m_2}{M^{1/3}} .
    $$

4. *Circular limit.* At $e = 0$ part 1 is the separation law of the [leading-order quadrupole chirp](../binary-black-hole-coalescence/leading-order-quadrupole-chirp.md), and with the gravitational-wave frequency $f_{\mathrm{gw}} = 2/P_b$ part 3 is its chirp law $\dot f_{\mathrm{gw}} = \tfrac{96}{5}\pi^{8/3}(G\mathcal{M}/c^3)^{5/3} f_{\mathrm{gw}}^{11/3}$. At fixed masses and $P_b$, an eccentric orbit decays $f(e)$ times faster than a circular one.

**Regime.** These are exact consequences of the model. The model describes a real binary at leading (quadrupole, 2.5 post-Newtonian) order of radiation reaction, provided that the bodies act as point masses (no tidal or spin–orbit effects at the accuracy considered), the orbit is otherwise Keplerian, and the evolution is adiabatic: the fractional change of $a$ and $e$ per orbit is small. For PSR B1913+16 the fractional change of $P_b$ per orbit is $|\dot P_b| \approx 2.4 \times 10^{-12}$, so the averaged description applies with a wide margin, while relativistic precession of the periastron, which leaves $\dot P_b$ unaffected at this order, is separate physics.

## Depends on

- [Gravitational radiation from an eccentric Keplerian binary](eccentric-binary-gravitational-radiation.md): the orbit-averaged losses that define the model
- [Leading-order quadrupole chirp of a quasi-circular binary](../binary-black-hole-coalescence/leading-order-quadrupole-chirp.md): the separation and chirp laws that part 4 identifies as the case $e = 0$

## Proof depends on

- [Gravitational radiation from an eccentric Keplerian binary](eccentric-binary-gravitational-radiation.md): the closed forms of the energy and angular-momentum losses
- [Leading-order quadrupole chirp of a quasi-circular binary](../binary-black-hole-coalescence/leading-order-quadrupole-chirp.md): the circular laws compared in part 4

## Expansion

Part 1: $\dot E = (G\mu M / 2a^2)\, \dot a$ gives $\dot a$; differentiating $L^2 = \mu^2 GM a(1 - e^2)$ gives $2L\dot L = \mu^2 G M\big((1 - e^2)\dot a - 2ae\dot e\big)$, which with $\dot L = -|\langle \dot{\vec L} \rangle|$ yields $\dot e$. Part 2: $\dot e / e$ is a negative continuous function, so $e = 0$ is invariant and $e$ decreases; dividing the two equations gives $d\ln a / de = \tfrac{12}{19 e} + \tfrac{2e}{1 - e^2} + \tfrac{870}{2299} \cdot \tfrac{(121/152)\, e}{1 + (121/304) e^2}$, whose integral is the stated relation. Part 3: $\dot P_b / P_b = \tfrac32 \dot a / a$ and $a^3 = GM (P_b / 2\pi)^2$. Blanchet states the same results as Eqs. (10a)–(13): $E$ and $L$ in (10), $\dot P_b$ in (11), $\dot e$ in terms of $P_b$ in (12), and the integral of motion $e^2(1 - e^2)^{-19/6}(1 + \tfrac{121}{304}e^2)^{145/121} = c_0 P_b^{19/9}$ in (13), which is the relation of part 2 raised to the power $19/6$, since $P_b^{19/9} \propto a^{19/6}$ and $\tfrac{145}{121}\cdot\tfrac{6}{19} = \tfrac{870}{2299}$. Part 4 substitutes $e = 0$ and $\mu M^{2/3} = \mathcal{M}^{5/3}$. The derivative of the logarithm in part 2 and the identities in parts 1 and 3 were each checked numerically against the stated closed forms, to rounding error.

## Sources

- P. C. Peters, "Gravitational Radiation and the Motion of Two Point Masses", *Physical Review* 136 (1964), B1224–B1232. [doi:10.1103/PhysRev.136.B1224](https://doi.org/10.1103/PhysRev.136.B1224)
- P. C. Peters and J. Mathews, "Gravitational Radiation from Point Masses in a Keplerian Orbit", *Physical Review* 131 (1963), 435–440. [doi:10.1103/PhysRev.131.435](https://doi.org/10.1103/PhysRev.131.435)
- L. Blanchet, "Gravitational Radiation from Post-Newtonian Sources and Inspiralling Compact Binaries", *Living Reviews in Relativity* 17 (2014), 2. [doi:10.12942/lrr-2014-2](https://doi.org/10.12942/lrr-2014-2); [arXiv:1310.1528v2](https://arxiv.org/abs/1310.1528v2), §1.2, Eqs. (9)–(13), p. 10 (the balance equations, the Newtonian energy and angular momentum, the period and eccentricity rates, and the integral of motion).
- J. M. Weisberg and Y. Huang, "Relativistic Measurements from Timing the Binary Pulsar PSR B1913+16", *The Astrophysical Journal* 829 (2016), 55, eq. (22) (the period-derivative formula in this form), read from arXiv:1606.02744v1. [doi:10.3847/0004-637X/829/1/55](https://doi.org/10.3847/0004-637X/829/1/55)
