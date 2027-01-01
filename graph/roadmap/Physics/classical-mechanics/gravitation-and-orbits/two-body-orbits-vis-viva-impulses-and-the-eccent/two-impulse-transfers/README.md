# Two-impulse transfers between circular orbits

For a given departure velocity, energy and angular momentum fix the transverse velocity and the squared radial speed at arrival. The resulting cost bound applies even to unbound coasts. The prograde half ellipse attains it.

- [Two-impulse cost between coplanar circles](two-impulse-cost-between-coplanar-circles.md)
- [Energy and angular momentum of a planar Kepler arc](energy-and-angular-momentum-of-a-planar-kepler-arc.md)
- [Apsidal radii and conic parameters for bound Kepler motion](apsidal-radii-and-conic-parameters-for-bound-kepler-motion.md)
- [Speeds and elapsed time between successive Kepler apses](speeds-and-elapsed-time-between-successive-kepler-apses.md)
- [Minimum of the normalized two-impulse cost](minimum-of-the-normalized-two-impulse-cost.md)
- [Endpoint velocities and cost of a planar transfer](coast-endpoints-and-normalized-impulse-cost.md)
- [Geometry of a Hohmann transfer](hohmann-transfer-geometry.md)
- [Joining the circular motions to a half ellipse](joining-the-circles-to-a-half-ellipse.md)
- [Minimum cost of a coplanar two-impulse transfer](minimum-cost-of-a-coplanar-two-impulse-transfer.md)

The endpoints here lie on circles. For coaxial elliptic end orbits, can both impulses be placed at apses? This question falls outside the circular result and needs its own statement and source, with explicit hypotheses on the relative alignment and intersections of the orbits.

## Sources

- L. Xie, Y. Zhang and J. Xu, [*Hohmann Transfer via Constrained Optimization*](https://arxiv.org/pdf/1712.01512v1#page=3), arXiv:1712.01512v1, published in *Frontiers of Information Technology & Electronic Engineering* 19 (2018), 1444–1458, §II, pp. 3–9, (1)–(7), Theorem II.1 and (23)–(24), for the coplanar global comparison and the minimizing impulses. Compare the pinned Physlib [lower bound for a planar Newtonian coast](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/Hohmann/Optimality/PublicStatement.lean#L56 "ClassicalMechanics.HohmannOptimality.global_two_impulse_newton_lower_bound").
- S. Widnall and J. Peraire, [*Orbit Transfers and Interplanetary Trajectories*](https://ocw.mit.edu/courses/16-07-dynamics-fall-2009/e6393974ce4ed22b095f2e1d1a6a8e81_MIT16_07F09_Lec17.pdf#page=2), MIT 16.07, Lecture L17, Fall 2008, version 2.0, pp. 2–3, (1)–(2) and the two following impulse formulas, for the construction and cost; pp. 5–6 for the three-impulse comparison. Compare the pinned Physlib [existence and impulse formulas](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/Hohmann/Dynamics/PublicStatement.lean#L79 "ClassicalMechanics.HohmannTransfer.exists_hohmann_transfer").
- M. Avendaño, V. Martín-Molina, J. Martín-Morales and J. Ortigas-Galindo, [*An algebraic approach to the minimum-cost multi-impulse orbit transfer problem*](https://arxiv.org/pdf/1508.02243v1#page=2), arXiv:1508.02243v1, published in *J. Guidance, Control, and Dynamics* 39 (2016), 1734–1743, §1, p. 1, for the distinction between two and three impulses; §2, p. 3, restriction before (6), and §5, pp. 8–10, (28) and the comparison following it, for the case of nondegenerate elliptic transfer orbits.
- Earlier reference: M. Pontani, [*Simple Method to Determine Globally Optimal Orbital Transfers*](https://doi.org/10.2514/1.38143), *J. Guidance, Control, and Dynamics* 32 (2009), 899–914, introduction and §III, including §III.C (not read; unverified).
