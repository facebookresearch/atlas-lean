# Bekenstein–Hawking entropy and the first law of black-hole mechanics

With the horizon area $A = 16\pi M^2$ and the temperature $T_H = 1/(8\pi M)$ of the Schwarzschild horizon, the entropy $S = A/4$ is the unique function of $M$ vanishing at $M = 0$ that satisfies the first law $dM = T_H\,dS$. The heat capacity $-8\pi M^2$ is negative.

Work in units $G = c = \hbar = k_B = 1$. For a Schwarzschild black hole of mass $M > 0$ let $A(M) = 16\pi M^2$ be its [horizon area](schwarzschild-metric.md), $T_H(M) = 1/(8\pi M)$ its [Hawking temperature](hawking-temperature-of-a-black-hole.md), agreeing with the inverse of the [regular Euclidean period](euclidean-schwarzschild-periodicity.md) $8\pi M = 2\pi/\kappa$, where $\kappa = 1/(4M)$ is the surface gravity of the [near-horizon limit](rindler-limit-near-the-schwarzschild-horizon.md), and

$$
S_{BH}(M) = \frac{A(M)}{4} = 4\pi M^2 .
$$

1. $\dfrac{dS_{BH}}{dM} = \dfrac{1}{T_H(M)}$ for all $M > 0$, that is $dM = T_H\, dS_{BH}$.
2. $S_{BH}$ is the unique $C^1$ function $S$ on $(0, \infty)$ with $S' = 1/T_H$ and $\lim_{M \to 0} S(M) = 0$.
3. The heat capacity is $C = dM/dT_H = -8\pi M^2 < 0$: the hole gets hotter as it loses energy.
4. Suppose two Schwarzschild black holes of masses $M_1, M_2 > 0$ merge into a Schwarzschild black hole of mass $M_3$ with $M_3 \le M_1 + M_2$, and the horizon area does not decrease, $A(M_3) \ge A(M_1) + A(M_2)$. Then the radiated fraction of the mass satisfies

    $$
    \frac{M_1 + M_2 - M_3}{M_1 + M_2} \le 1 - \frac{\sqrt{M_1^2 + M_2^2}}{M_1 + M_2} \le 1 - \frac{1}{\sqrt2} ,
    $$

    with equality in the last step exactly when $M_1 = M_2$.

In SI units $S_{BH} = k_B c^3 A / (4 G \hbar)$ with $A = 16\pi G^2 M^2 / c^4$. Part 4 takes the area theorem as a hypothesis; the identification of $S_{BH}$ with a thermodynamic entropy, the generalized second law and the statistical counting of microstates are physics inputs from the cited sources.

## Depends on

- [Schwarzschild metric](schwarzschild-metric.md): the horizon area $A = 16\pi M^2$
- [Regularity of the Euclidean Schwarzschild metric fixes its period](euclidean-schwarzschild-periodicity.md): the period $8\pi M$ whose inverse agrees with $T_H$
- [Rindler limit near the Schwarzschild horizon](rindler-limit-near-the-schwarzschild-horizon.md): the surface gravity $\kappa = 1/(4M)$
- [Hawking temperature of a Schwarzschild black hole](hawking-temperature-of-a-black-hole.md): the thermal derivation of $T_H(M) = 1/(8\pi M)$

## Proof depends on

- [Schwarzschild metric](schwarzschild-metric.md): the area formula
- [Regularity of the Euclidean Schwarzschild metric fixes its period](euclidean-schwarzschild-periodicity.md): the regular period
- [Rindler limit near the Schwarzschild horizon](rindler-limit-near-the-schwarzschild-horizon.md): the value of the surface gravity

## Expansion

Part 1: $d(4\pi M^2)/dM = 8\pi M$. Part 2: two antiderivatives differ by a constant, fixed by the limit. Part 3: $dT_H/dM = -1/(8\pi M^2)$. Part 4: $A \propto M^2$ turns the area hypothesis into $M_3 \ge \sqrt{M_1^2 + M_2^2}$, and $\sqrt{M_1^2 + M_2^2} \ge (M_1 + M_2)/\sqrt2$ by the quadratic-mean inequality. The algebra is elementary; the content of a full expansion is the physics: the four laws of black-hole mechanics (as in Bardeen, Carter and Hawking), the area theorem under the null energy condition, and the semiclassical temperature.

## Sources

- J. D. Bekenstein, "Black Holes and Entropy", *Physical Review D* 7 (1973), 2333–2346. [doi:10.1103/PhysRevD.7.2333](https://doi.org/10.1103/PhysRevD.7.2333)
- J. M. Bardeen, B. Carter and S. W. Hawking, "The four laws of black hole mechanics", *Communications in Mathematical Physics* 31 (1973), 161–170. [doi:10.1007/BF01645742](https://doi.org/10.1007/BF01645742)
- S. W. Hawking, "Gravitational Radiation from Colliding Black Holes", *Physical Review Letters* 26 (1971), 1344–1346. [doi:10.1103/PhysRevLett.26.1344](https://doi.org/10.1103/PhysRevLett.26.1344)
- S. W. Hawking, "Particle creation by black holes", *Communications in Mathematical Physics* 43 (1975), 199–220. [doi:10.1007/BF02345020](https://doi.org/10.1007/BF02345020)
- L. Susskind, The Theoretical Minimum, Cosmology and Black Holes (Winter 2011), lectures "Black hole entropy" and "Black hole entropy 2". [lecture page](https://theoreticalminimum.com/courses/topics-string-theory/2011/winter/lecture-6)
- L. Susskind, The Theoretical Minimum, Statistical Mechanics (Spring 2009), lecture 5, "Diatomic molecules and black hole thermodynamics". [lecture page](https://theoreticalminimum.com/courses/statistical-mechanics/2009/spring/lecture-5)
