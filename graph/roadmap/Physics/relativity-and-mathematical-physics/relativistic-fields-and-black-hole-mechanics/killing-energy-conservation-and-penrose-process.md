# Conserved Killing energy and the Penrose process

**Theorem.** Along every affinely parametrized geodesic, $-g(\dot\gamma, \xi)$ is constant for a Killing field $\xi$. In a Kerr ergoregion a future-directed timelike momentum can have negative Killing energy, so a body that splits there can produce a fragment whose conserved Killing energy exceeds that of the incoming body, while matter crossing the horizon obeys $E \ge \Omega_H L$.

Setting. $(M, g)$ is a smooth time-oriented Lorentzian manifold of signature $(-, +, \dots, +)$ with Levi-Civita connection $\nabla$ ([Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)), and $\xi$ is a Killing vector field, $\nabla_a \xi_b + \nabla_b \xi_a = 0$. For a tangent vector $p$ put $E_\xi(p) = -g(p, \xi)$.

1. (Conservation.) If $\gamma$ is a geodesic, $\nabla_{\dot\gamma}\dot\gamma = 0$, then $E_\xi(\dot\gamma(\lambda))$ does not depend on $\lambda$. The same holds for the momentum $p = m\dot\gamma$ of a test particle of mass $m > 0$ on a timelike geodesic, and for any affinely parametrized null geodesic.
2. (Additivity at a decay.) If at an event $q$ a momentum $p_0 \in T_qM$ splits as $p_0 = p_1 + p_2$ (local conservation of four-momentum), then $E_\xi(p_0) = E_\xi(p_1) + E_\xi(p_2)$.
3. (Penrose process in Kerr.) Take the Kerr metric with $M > 0$, $0 < |a| \le M$, in the conventions of [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md), with $\xi = \partial_t$ and $\psi = \partial_\phi$. At every point $q$ of the ergoregion $r_+ < r < M + \sqrt{M^2 - a^2\cos^2\theta}$ of [the Kerr ergoregion](../../physical-cosmology/rotating-black-holes/kerr-ergoregion.md), $\xi$ is spacelike, so by [negative Killing energy](../../physical-cosmology/rotating-black-holes/negative-killing-energy.md) there is a future-directed timelike $p_1 \in T_qM$ with $E_\xi(p_1) < 0$. Consequently, for every future-directed timelike $p_0 \in T_qM$ with $E_\xi(p_0) > 0$ such that $p_2 = p_0 - p_1$ is future-directed causal, part 2 gives $E_\xi(p_2) = E_\xi(p_0) - E_\xi(p_1) > E_\xi(p_0)$, and by part 1 these values are carried unchanged along the geodesics of the fragments.
4. (Horizon bound.) On the horizon $r = r_+$, continued in ingoing Kerr coordinates, the Killing field $\chi = \xi + \Omega_H \psi$ with $\Omega_H = a/(r_+^2 + a^2)$ is null and normal to the horizon ([frame dragging around a Kerr black hole](../../physical-cosmology/rotating-black-holes/kerr-frame-dragging.md)), and it is future-directed: it is the limit, as $r \to r_+$, of the future-directed timelike tangents $\partial_t + \Omega\, \partial_\phi$ of the circular observers of that page, whose admissible angular velocities $\Omega$ tend to $\Omega_H$ (Reall, §7.3). Hence every future-directed causal $p$ at a horizon point has

    $$
    E_\xi(p) - \Omega_H\, L_\psi(p) = -g(p, \chi) \ge 0, \qquad L_\psi(p) = g(p, \psi),
    $$

    with equality for $p \neq 0$ exactly when $p$ is a positive multiple of $\chi$. In particular a particle of negative Killing energy can cross the horizon only if $L_\psi(p) \le E_\xi(p)/\Omega_H < 0$ when $a > 0$: it must carry angular momentum against the rotation of the hole.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)
- [Ergosurface and ergoregion of a Kerr black hole](../../physical-cosmology/rotating-black-holes/kerr-ergoregion.md)
- [Negative Killing energy where the Killing field is spacelike](../../physical-cosmology/rotating-black-holes/negative-killing-energy.md)
- [Frame dragging around a Kerr black hole](../../physical-cosmology/rotating-black-holes/kerr-frame-dragging.md)

## Proof depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Ergosurface and ergoregion of a Kerr black hole](../../physical-cosmology/rotating-black-holes/kerr-ergoregion.md)
- [Negative Killing energy where the Killing field is spacelike](../../physical-cosmology/rotating-black-holes/negative-killing-energy.md)
- [Frame dragging around a Kerr black hole](../../physical-cosmology/rotating-black-holes/kerr-frame-dragging.md)

## Remarks

Part 1 is $\frac{d}{d\lambda} g(\dot\gamma, \xi) = g(\dot\gamma, \nabla_{\dot\gamma}\xi) = \dot\gamma^a \dot\gamma^b \nabla_a \xi_b = 0$, by the geodesic equation and the antisymmetry of $\nabla_a\xi_b$. If a fragment of energy $E$ and angular momentum $L$ falls in and the hole settles to a Kerr hole with $\delta M = E$ and $\delta J = L$, part 4 gives $\delta M \ge \Omega_H\, \delta J$; Christodoulou showed this is equivalent to $\delta M_{\mathrm{irr}} \ge 0$ for the [irreducible mass](../../physical-cosmology/rotating-black-holes/kerr-irreducible-mass.md), which bounds the energy the Penrose process can extract.

## Sources

- R. Penrose, "Gravitational collapse: the role of general relativity", *Rivista del Nuovo Cimento* 1 (1969), 252–276; reprinted in *General Relativity and Gravitation* 34 (2002), 1141–1165.
- R. Penrose and R. M. Floyd, "Extraction of rotational energy from a black hole", *Nature Physical Science* 229 (1971), 177–179. https://doi.org/10.1038/physci229177a0
- D. Christodoulou, "Reversible and irreversible transformations in black-hole physics", *Physical Review Letters* 25 (1970), 1596–1597. https://doi.org/10.1103/PhysRevLett.25.1596
- H. S. Reall, [*Black Holes*](http://www.damtp.cam.ac.uk/user/hsr1000/black_holes_lectures_2024.pdf), Cambridge Part III (2024), §7.3 (the Killing field $\partial_t + \Omega_H \partial_\phi$ normal to the future horizon $r = r_+$) and §7.6 (the Penrose process).
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984. https://doi.org/10.7208/chicago/9780226870373.001.0001, Appendix C.3 (conserved quantities along geodesics from Killing fields) and §12.4 (energy extraction from black holes).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §30.6 (Killing vectors and energy flow) and §30.7 (energy outflow from negative-energy orbits).
