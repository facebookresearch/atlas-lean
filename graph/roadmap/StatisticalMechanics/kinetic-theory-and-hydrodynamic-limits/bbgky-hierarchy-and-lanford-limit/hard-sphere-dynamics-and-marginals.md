# Hard-sphere N-particle flow and s-particle marginals

On the excluded-volume phase space $\mathcal{D}_N^\varepsilon$ of $N$ hard spheres of diameter $\varepsilon > 0$ in $\mathbb{R}^d$, free motion with elastic specular reflections preserves Lebesgue measure and evolves symmetric probability densities via $s$-particle marginals.

Let $d \ge 2$, $N \ge 1$, and sphere diameter $\varepsilon > 0$. Define the $N$-particle hard-sphere configuration–velocity phase space

$$
\mathcal{D}_N^\varepsilon = \big\{ Z_N = (x_1, \dots, x_N, v_1, \dots, v_N) \in (\mathbb{R}^d)^N \times (\mathbb{R}^d)^N : |x_i - x_j| > \varepsilon \text{ for all } i \neq j \big\}.
$$

Between collisions, particles move freely ($\dot{x}_i = v_i$, $\dot{v}_i = 0$). Whenever two spheres $(i, j)$ reach $|x_i - x_j| = \varepsilon$ with incoming relative velocity $(v_i - v_j) \cdot \omega_{ij} < 0$ where $\omega_{ij} = (x_i - x_j) / \varepsilon \in \mathbb{S}^{d-1}$, their velocities undergo the instantaneous elastic specular reflection

$$
v'_i = v_i - \big((v_i - v_j) \cdot \omega_{ij}\big)\, \omega_{ij},
\qquad
v'_j = v_j + \big((v_i - v_j) \cdot \omega_{ij}\big)\, \omega_{ij}.
$$

On the full-measure subset of initial states avoiding grazing collisions, triple collisions, and infinitely many collisions in finite time (established by Alexander, 1975), these collision rules define a global, time-reversible, Lebesgue-measure-preserving flow $\Psi_N^t : \mathcal{D}_N^\varepsilon \to \mathcal{D}_N^\varepsilon$.

For a symmetric (exchangeable) probability density $f_N(t, Z_N)$ solving the Liouville transport equation $f_N(t, Z_N) = f_N(0, \Psi_N^{-t} Z_N)$ on $\mathcal{D}_N^\varepsilon$, its *$s$-particle marginal* ($1 \le s \le N$) on $\mathcal{D}_s^\varepsilon$ is

$$
f_N^{(s)}(t, Z_s) = \int_{(\mathbb{R}^{2d})^{N - s}} f_N(t, Z_s, x_{s+1}, \dots, x_N, v_{s+1}, \dots, v_N)\, \mathbf{1}_{\mathcal{D}_N^\varepsilon}(Z_N)\, dx_{s+1} \cdots dv_N.
$$

## Depends on

- [Hard-sphere excluded-volume phase space](hard-sphere-excluded-volume-phase-space.md)
- [Hard-sphere motion with elastic reflection](hard-sphere-motion-with-elastic-reflection.md)
- [Pathological hard-sphere trajectories](pathological-hard-sphere-trajectories.md)
- [Almost-everywhere absence of pathological hard-sphere trajectories](almost-everywhere-nonpathological-hard-sphere-motion.md)
- [Elastic Boltzmann collision operator](../../../Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/elastic-boltzmann-collision-operator.md): elastic binary collision law

## Proof depends on

- [Almost-everywhere absence of pathological hard-sphere trajectories](almost-everywhere-nonpathological-hard-sphere-motion.md): the null set of initial states leading to pathological trajectories
- [Elastic Boltzmann collision operator](../../../Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/elastic-boltzmann-collision-operator.md): involution and unit Jacobian of elastic velocity reflection
- GSRT, section “The $N$-particle flow”, lemma labeled `sizehardspheres` and the iteration in the proof of the proposition labeled `flowwelldefined`
- GSRT, equation labeled `marginalHS`: the definition of the $s$-particle marginal

## Expansion

The flow $\Psi_N^t$ is defined through Alexander's theorem that, for Lebesgue-almost every initial state in $\mathcal{D}_N^\varepsilon$, the hard-sphere dynamics has no grazing collisions, no multiple collisions and finitely many collisions in every bounded time interval. No page states that theorem yet; a planned page for it, listed under `## Depends on`, would make this definition ready.

Establish the measure invariance of the hard-sphere flow used in the proof of the proposition labeled `flowwelldefined`, including reflections at the boundary; relate this step to [Liouville's theorem for Hamiltonian flows](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md). Prove the geometric measure estimate in the lemma labeled `sizehardspheres`, whose proof concludes “and the lemma follows directly.” Justify the null-set removal of grazing collisions and the velocity-ball stability used in the iteration. Establish the time reversibility asserted for $\Psi_N^t$.

Specify the state space of $\Psi_N^t$ at collision times, when the source's reflection law applies on $\partial\mathcal{D}_N^\varepsilon$ whereas the displayed domain uses strict separation.

## Sources

- R. K. Alexander, *The Infinite Hard Sphere System*, Ph.D. thesis, University of California, Berkeley, 1975.
- C. Cercignani, R. Illner, and M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer, 1994, Chapter 2, §2.2, [doi:10.1007/978-1-4419-8524-8](https://doi.org/10.1007/978-1-4419-8524-8).
- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, Zurich Lectures in Advanced Mathematics, EMS, 2013, §4.1 (in the numbering of arXiv:1208.5753), [doi:10.4171/129](https://doi.org/10.4171/129).
