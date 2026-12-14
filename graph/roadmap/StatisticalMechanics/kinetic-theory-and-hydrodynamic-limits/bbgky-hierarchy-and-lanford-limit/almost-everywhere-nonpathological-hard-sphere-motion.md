# Almost-everywhere absence of pathological hard-sphere trajectories

Fix integers $d \ge 2$ and $N \ge 1$ and a sphere diameter $\varepsilon>0$. For [hard-sphere motion with elastic reflection](hard-sphere-motion-with-elastic-reflection.md) starting in the [hard-sphere excluded-volume phase space](hard-sphere-excluded-volume-phase-space.md) $\mathcal{D}_N^\varepsilon$, the set of initial states leading to a [pathological trajectory](pathological-hard-sphere-trajectories.md) has Lebesgue measure zero in $\mathbb{R}^{2dN}$.

## Depends on

- [Hard-sphere excluded-volume phase space](hard-sphere-excluded-volume-phase-space.md)
- [Hard-sphere motion with elastic reflection](hard-sphere-motion-with-elastic-reflection.md)
- [Pathological hard-sphere trajectories](pathological-hard-sphere-trajectories.md)

## Proof depends on

- GSRT, section “The $N$-particle flow”, lemma labeled `sizehardspheres`: the short-time measure estimate for initial states for which one particle collides with two others.
- GSRT, proof of the proposition labeled `flowwelldefined`: removal of grazing collisions, stability of the velocity ball, invariance of measure by the flow, iteration over time intervals, intersection of exceptional sets, and a countable union over increasing time and phase-space bounds.

## Expansion

Establish preservation of Lebesgue measure by the hard-sphere flow, including reflections at the boundary, as invoked in the proof by “Since  the measure is invariant by the flow”. Relate this boundary-flow step to [Liouville's theorem for Hamiltonian flows](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md).

Prove the geometric measure estimate in the lemma labeled `sizehardspheres`; its proof gives an inclusion in a set with two pairwise distances in a thin shell and concludes “and the lemma follows directly.” Justify the null-set removal of grazing collisions and the stability of the velocity ball used in the iteration.

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, Zurich Lectures in Advanced Mathematics, EMS, 2013, [doi:10.4171/129](https://doi.org/10.4171/129); in the version read: arXiv:1208.5753, section “The $N$-particle flow”, proposition labeled `flowwelldefined`, lemma labeled `sizehardspheres`, and their proofs.
