# Hohmann minimum between coplanar circular orbits

Fix a gravitational parameter $\mu>0$ and concentric, coplanar circular orbits of radii $0<r_1<r_2$ with the same sense of revolution. Among coplanar two-impulse transfers with free endpoint phases and free flight time, the least total velocity change is

$$
\Delta v_H=\sqrt{\frac{\mu}{r_1}}\left(\sqrt{\frac{2r_2}{r_1+r_2}}-1\right)
+\sqrt{\frac{\mu}{r_2}}\left(1-\sqrt{\frac{2r_1}{r_1+r_2}}\right).
$$

The **Hohmann transfer** attains this minimum. Its first tangential impulse enters the prograde ellipse with periapsis radius $r_1$ and apoapsis radius $r_2$. After half a period a second tangential impulse places the body on the outer circle. The competing impulses need not be tangential.

## Remarks

The source's claims beyond the statement above. For a sufficiently large ratio of the outer radius to the inner one, three impulses can cost less. The two intermediate ellipses can share an apoapsis beyond the outer circle.

## Depends on

- [Two-impulse cost between coplanar circles](two-impulse-cost-between-coplanar-circles.md)
- [Velocity after a tangential impulse](../tangential-impulse.md)

## Proof depends on

- [On a circular orbit the speed squared is μ / R and the speed √(μ / R)](../norm-vel-sq.md)
- [Speeds and energy at the apses of a Kepler ellipse](speeds-and-energy-at-the-apses-of-a-kepler-ellipse.md)
- [Vis-viva after a tangential impulse, for v ≠ 0 and negative new energy](../vis-viva-tangential-impulse.md): the energy check at the first tangential jump, not a restriction on competitors.
- [Energy and angular momentum of a planar Kepler arc](energy-and-angular-momentum-of-a-planar-kepler-arc.md)
- [Minimum of the normalized two-impulse cost](minimum-of-the-normalized-two-impulse-cost.md)

## Related topics

- [Mission resource ledgers and burn costs](../../../flight-and-spaceflight/mission-resource-ledgers-and-burn-costs/README.md)

## Expansion

Formalize the passage from arbitrary planar coast endpoints to the normalized cost constraint, without assuming a bound coast. Separately join the two circular motions to the half ellipse and verify that they attain the bound. A comparison for coaxial elliptic end orbits would require a separate statement and source: specify the relative alignment and intersection hypotheses before asking whether both impulses can be placed at apses.

## Sources

- L. Xie, Y. Zhang and J. Xu, [*Hohmann Transfer via Constrained Optimization*](https://arxiv.org/pdf/1712.01512v1#page=3), arXiv:1712.01512v1, published in *Frontiers of Information Technology & Electronic Engineering* 19 (2018), 1444–1458, §II, pp. 3–9, (1)–(7), Theorem II.1 and (23)–(24), for the coplanar global comparison and the minimizing impulses. Compare the pinned Physlib [lower bound for a planar Newtonian coast](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/Hohmann/Optimality/PublicStatement.lean#L56 "ClassicalMechanics.HohmannOptimality.global_two_impulse_newton_lower_bound").
- S. Widnall and J. Peraire, [*Orbit Transfers and Interplanetary Trajectories*](https://ocw.mit.edu/courses/16-07-dynamics-fall-2009/e6393974ce4ed22b095f2e1d1a6a8e81_MIT16_07F09_Lec17.pdf#page=2), MIT 16.07, Lecture L17, Fall 2008, version 2.0, pp. 2–3, (1)–(2) and the two following impulse formulas, for the construction and cost; pp. 5–6 for the three-impulse comparison. Compare the pinned Physlib [existence and impulse formulas](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/Hohmann/Dynamics/PublicStatement.lean#L79 "ClassicalMechanics.HohmannTransfer.exists_hohmann_transfer").
- M. Avendaño, V. Martín-Molina, J. Martín-Morales and J. Ortigas-Galindo, [*An algebraic approach to the minimum-cost multi-impulse orbit transfer problem*](https://arxiv.org/pdf/1508.02243v1#page=2), arXiv:1508.02243v1, published in *J. Guidance, Control, and Dynamics* 39 (2016), 1734–1743, §1, p. 1, for the distinction between two and three impulses; §2, p. 3, restriction before (6), and §5, pp. 8–10, (28) and the comparison following it, for the case of nondegenerate elliptic transfer orbits.
- Earlier reference: M. Pontani, [*Simple Method to Determine Globally Optimal Orbital Transfers*](https://doi.org/10.2514/1.38143), *J. Guidance, Control, and Dynamics* 32 (2009), 899–914, introduction and §III, including §III.C (not read; unverified).
