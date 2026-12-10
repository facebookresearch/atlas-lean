# Oppenheimer–Snyder model of homogeneous dust collapse

The Oppenheimer–Snyder model glues a ball of homogeneous pressureless dust, whose interior is a time-reversed, spatially flat Friedmann universe, to the Schwarzschild exterior of the same mass along the comoving surface of the ball. The surface falls freely, starting from rest at infinity, and no thin shell sits on it.

Work in geometric units $G = c = 1$ with signature $(-,+,+,+)$. Fix a mass $M > 0$ and a comoving radius $R_b > 0$ of the ball, and put

$$
\tau_c = \frac{2}{3}\,\frac{R_b^{3/2}}{(2M)^{1/2}}, \qquad a(\tau) = \Big(1 - \frac{\tau}{\tau_c}\Big)^{2/3} \quad (\tau < \tau_c).
$$

- **Interior.** $\mathcal I = \{(\tau, R, \theta, \varphi) : \tau < \tau_c,\ 0 \le R \le R_b\}$ with metric $g_{\mathcal I} = -d\tau^2 + a(\tau)^2\big(dR^2 + R^2 d\Omega^2\big)$, dust four-velocity $u = \partial_\tau$, rest density $\rho(\tau) = 1/\big(6\pi(\tau_c - \tau)^2\big)$ and stress-energy $T = \rho\, u^\flat \otimes u^\flat$. The areal radius is $r = a(\tau)R$.
- **Exterior.** The part of the [Schwarzschild spacetime](../black-holes/schwarzschild-metric.md) of mass $M$, extended across $r = 2M$ by [Kruskal–Szekeres coordinates](../black-holes/kruskal-szekeres-coordinates.md), that lies outside the worldtube swept by the round spheres along a radial timelike geodesic $\gamma$ with energy per unit mass $E = 1$, parametrized by proper time $\tau$ so that its areal radius is $r_b(\tau) = R_b\,a(\tau)$.
- **Gluing.** The sphere $\{\tau\} \times \{R_b\} \times S^2$ of $\mathcal I$ is identified with the sphere of $\gamma$ at proper time $\tau$, angles matched.

The glued spacetime has the following properties.

1. In $\mathcal I$ the [Einstein equation](../general-relativity-foundations/einstein-equation-with-matter.md) $G_{ab} = 8\pi T_{ab}$ is satisfied with $\Lambda = 0$, the dust worldlines are geodesics, and $(\dot a/a)^2 = 8\pi\rho/3$, $\ddot a/a = -4\pi\rho/3$, $\rho a^3 = \rho(0)$.
2. $\frac{4\pi}{3}\rho(\tau)\,r_b(\tau)^3 = M$ for every $\tau < \tau_c$, and $\dot r_b^{\,2} = 2M/r_b$, the radial equation of a geodesic with $E = 1$.
3. Darmois–Israel conditions: on the boundary hypersurface both sides induce the metric $-d\tau^2 + r_b(\tau)^2 d\Omega^2$, and both extrinsic curvatures $K_{ab} = e_a^{\ \alpha} e_b^{\ \beta}\, \nabla_\alpha n_\beta$, where $e_a$ are the boundary coordinate tangent vectors and $n$ is the unit normal pointing to increasing areal radius, equal $\mathrm{diag}\big(0,\ r_b,\ r_b\sin^2\theta\big)$ in the coordinates $(\tau,\theta,\varphi)$. The boundary therefore carries no surface stress-energy, and the Einstein equation is satisfied across it in the distributional sense.

## Depends on

- [Schwarzschild metric](../black-holes/schwarzschild-metric.md)
- [Kruskal–Szekeres coordinates](../black-holes/kruskal-szekeres-coordinates.md)
- [Einstein field equation with matter and cosmological constant](../general-relativity-foundations/einstein-equation-with-matter.md)
- [Proper time and freely falling test particles](../general-relativity-foundations/geodesic-motion-proper-time.md)

## Proof depends on

- [Schwarzschild metric](../black-holes/schwarzschild-metric.md)
- [Kruskal–Szekeres coordinates](../black-holes/kruskal-szekeres-coordinates.md)
- [Einstein field equation with matter and cosmological constant](../general-relativity-foundations/einstein-equation-with-matter.md)
- [Proper time and freely falling test particles](../general-relativity-foundations/geodesic-motion-proper-time.md)

## Expansion

Part 1 is the flat Friedmann dust model run backwards: with $t = \tau_c - \tau$ the scale factor is $(t/\tau_c)^{2/3}$ and the density $1/(6\pi t^2)$, the Einstein–de Sitter solution. Part 2 is $\frac{4\pi}{3}\cdot\frac{R_b^3}{6\pi\tau_c^2} = \frac{2R_b^3}{9\tau_c^2} = M$, and $\dot r_b = -(2M/r_b)^{1/2}$. Part 3 compares the two extrinsic curvatures of the round worldtube. The angular components agree because the interior gives $r_b\sqrt{1 - kR_b^2} = r_b$ with $k = 0$ while the exterior gives $r_b\sqrt{1 - 2M/r_b + \dot r_b^{\,2}} = r_b$. The $\tau\tau$ components both vanish: inside, the boundary is a comoving dust worldline, a geodesic; outside, the component is $-(\ddot r_b + M/r_b^2)/\sqrt{1 - 2M/r_b + \dot r_b^{\,2}}$, and $\ddot r_b = -M/r_b^2$. The sources fix the exterior mass and the free fall of the surface first and then verify the matching (Kanai, Siino and Hosoya, Eqs. (23)–(35); Blau, Eqs. (29.55)–(29.60) and (29.82)–(29.86)). The converse, that continuity of the induced metric and of the extrinsic curvature across a comoving boundary of a flat dust interior forces the exterior mass $\frac{4\pi}{3}\rho r_b^3$ and an $E = 1$ boundary geodesic, is not stated here; a page stating it needs a source that proves that direction.

Original notation. The 1939 paper uses signature $(+,-,-,-)$, the gravitational radius $r_0 = 2M$, comoving coordinates $(\tau, R)$ with line element $d\tau^2 - e^{\bar\omega}dR^2 - e^{\omega}d\Omega^2$ (its Eq. (13)), and Tolman's integral $e^{\bar\omega} = e^{\omega}\omega'^2/(4f^2(R))$ (Eq. (19)). It sets $f = 1$, finds $e^{\omega} = (F\tau + G)^{4/3}$ (Eq. (21)), chooses $G = R^{3/2}$ and $F = -\frac32 r_0^{1/2}(R/R_b)^{3/2}$ inside the star (Eq. (26)), so that $e^{\omega/2} = R\,a(\tau)$ is the areal radius above. The choice $f = 1$ is the marginally bound case, $E = 0$ in the modern Lemaître–Tolman–Bondi form $-d\tau^2 + (\partial_R r)^2 dR^2/(1 + 2E(R)) + r^2 d\Omega^2$, and it makes the interior spatially flat. The model usually presented in textbooks under the same name, collapse from rest at a finite radius with a closed Friedmann interior, is the case $1 + 2E = 1 - kR^2$ with $k > 0$; it obeys the same junction conditions with $\dot r_b^{\,2} = 2M/r_b - 2M/r_{\max}$.

Assumptions of the model, as stated in the paper: spherical symmetry, no rotation, no pressure, no escaping radiation or mass, and a constant gravitational mass. Each excludes physics of real collapse; the paper argues that pressure slows but does not stop collapse above the neutron-core limit.

## Sources

- J. R. Oppenheimer and H. Snyder, "On Continued Gravitational Contraction", *Physical Review* 56 (1939), 455–459, Section II, Eqs. (13)–(27) and (33)–(36). [doi:10.1103/PhysRev.56.455](https://doi.org/10.1103/PhysRev.56.455)
- W. Israel, "Singular hypersurfaces and thin shells in general relativity", *Il Nuovo Cimento B* 44 (1966), 1–14 (the junction conditions). [doi:10.1007/BF02710419](https://doi.org/10.1007/BF02710419)
- Y. Kanai, M. Siino and A. Hosoya, "Gravitational collapse in Painlevé–Gullstrand coordinates", *Progress of Theoretical Physics* 125 (2011), 1053–1065, arXiv:1008.0470v1, Section III A–B, Eqs. (15)–(35) (the flat dust interior, the density $1/(6\pi t^2)$, the imposed mass condition (23), the geodesic surface (24) and (31), and equal induced metrics and extrinsic curvatures (28)–(35)). Their definition (34) is $K_{\mu\nu} = -h_\mu^{\ \alpha} h_\nu^{\ \beta} \nabla_\beta n_\alpha$, with the same outward normal (33), so their angular components (35a)–(35b) are $-R(t)$ and $-R(t)\sin^2\theta$: the opposite sign of the convention used here. [arXiv:1008.0470v1](https://arxiv.org/abs/1008.0470v1)
- M. Blau, [*Lecture Notes on General Relativity*](http://www.blau.itp.unibe.ch/newlecturesGR.pdf), University of Bern (version of 24 November 2026), §§29.4–29.7, Eqs. (29.40)–(29.41) and (29.45)–(29.86): the $k = 0$ dust interior, the identification of the Schwarzschild mass with $\frac{4\pi}{3}\rho R^3$ for a surface falling from rest at infinity, the induced metric (29.60), the outward normal $N = \partial_r$ (29.73) and the definition $K_{\alpha\beta} = h_\alpha^{\ \gamma} h_\beta^{\ \delta} \nabla_\gamma N_\delta$ (29.76) used here, and the extrinsic-curvature matching $K^+ = K^-$ with angular components $R(\tau)(d\theta^2 + \sin^2\theta\, d\phi^2)$ and vanishing $uu$ component (29.82)–(29.86).
