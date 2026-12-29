# Pathological hard-sphere trajectories have measure zero

For a fixed number of hard spheres of fixed diameter, the initial configurations whose trajectory for positive times has a collision of more than two spheres, a grazing collision, or infinitely many collisions in a bounded time form a Lebesgue-null set.

Let $d \ge 2$, $N \ge 1$ and $\varepsilon > 0$. Then the initial configurations in the [hard-sphere phase space](hard-sphere-phase-space-and-collision-dynamics.md) $\mathcal{D}_N^\varepsilon$ whose trajectory for $t \ge 0$ is pathological form a set of Lebesgue measure zero in $\mathbb{R}^{2dN}$.

## Depends on

- [Hard-sphere phase space, collision law and pathological trajectories](hard-sphere-phase-space-and-collision-dynamics.md)

## Proof depends on

- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)

## Expansion

A good expansion adds pages for the bound $C\rho^{d(N-2)}\delta^2$, with $C$ fixed by $N$, $\varepsilon$ and $R$, on the measure of the configurations whose positions lie in the ball of radius $\rho$ of $\mathbb{R}^{dN}$ and whose velocities lie in the ball of radius $R$ of $\mathbb{R}^{dN}$, and for which some sphere meets two others within time $\delta < \varepsilon/2$ (Lemma 4.1.1), for the invariance of Lebesgue measure under the dynamics on time intervals without pathological collisions, for the fact that collisions are non-grazing outside a null set of initial configurations, and for the conservation of kinetic energy by the collision law, which keeps the ball of radius $R$ of velocities invariant.

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, Zurich Lectures in Advanced Mathematics, EMS, 2013, [doi:10.4171/129](https://doi.org/10.4171/129) (not read; unverified); read in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>, whose numbering is used here: Section 4.1, Proposition 4.1.1 with its proof, and Lemma 4.1.1.
- R. K. Alexander, *The Infinite Hard Sphere System*, Ph.D. thesis, University of California, Berkeley, 1975, which the source names for the complete proof (not read; unverified).
- R. K. Alexander, "Time evolution for infinitely many hard spheres", *Communications in Mathematical Physics* 49 (1976) 217–232, Proposition 4.3, where the source says the statement appears (not read; unverified).
