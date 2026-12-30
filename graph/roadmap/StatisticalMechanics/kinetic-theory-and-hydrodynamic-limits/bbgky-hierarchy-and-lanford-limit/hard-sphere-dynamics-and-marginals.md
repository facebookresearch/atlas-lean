# Hard-sphere N-particle flow and s-particle marginals

On the excluded-volume phase space $\mathcal{D}_N^\varepsilon$ of $N$ hard spheres of diameter $\varepsilon > 0$ in $\mathbb{R}^d$, free motion with elastic specular reflections preserves Lebesgue measure and evolves symmetric probability densities via $s$-particle marginals.

Let $d \ge 2$, $N \ge 1$ and $\varepsilon > 0$, and take the [hard-sphere phase space $\mathcal{D}_N^\varepsilon$, its dynamics and its pathological trajectories](recollision-geometry-and-pseudotrajectories/hard-sphere-phase-space-and-collision-dynamics.md). Let $R(x_1, \dots, x_N, v_1, \dots, v_N) = (x_1, \dots, x_N, -v_1, \dots, -v_N)$ be velocity reversal, and let $\mathcal{G}_N^\varepsilon$ be the set of $Z_N \in \mathcal{D}_N^\varepsilon$ such that neither the trajectory of $Z_N$ nor that of $R Z_N$ is pathological, a set of full measure in $\mathcal{D}_N^\varepsilon$. For $Z_N \in \mathcal{G}_N^\varepsilon$ and $t \ge 0$, let $\Psi_N^t Z_N$ be the configuration at time $t$ of the trajectory of $Z_N$, a point of the closure of $\mathcal{D}_N^\varepsilon$ that carries the velocities after the collision at a collision instant, and put $\Psi_N^{-t} = R\, \Psi_N^t\, R$ on $\mathcal{G}_N^\varepsilon$; the reversal $R$, the closure and the choice at collision instants are conventions of this page. This flow is time-reversible: for $t \ge 0$ other than a collision instant of $Z_N$, $R\, \Psi_N^t Z_N$ lies in $\mathcal{G}_N^\varepsilon$ and $\Psi_N^t (R\, \Psi_N^t Z_N) = R Z_N$. It preserves Lebesgue measure: for $t \ge 0$ and every measurable $A \subseteq \mathcal{D}_N^\varepsilon$, the set of $Z_N \in \mathcal{G}_N^\varepsilon$ with $\Psi_N^t Z_N \in A$ has the measure of $A$.

For a symmetric (exchangeable) probability density $f_N(t, Z_N)$ solving the Liouville transport equation $f_N(t, Z_N) = f_N(0, \Psi_N^{-t} Z_N)$ for $t \ge 0$ and $Z_N \in \mathcal{G}_N^\varepsilon$, its *$s$-particle marginal* ($1 \le s \le N$) on $\mathcal{D}_s^\varepsilon$ is

$$
f_N^{(s)}(t, Z_s) = \int_{(\mathbb{R}^{2d})^{N - s}} f_N(t, Z_s, x_{s+1}, \dots, x_N, v_{s+1}, \dots, v_N)\, \mathbf{1}_{\mathcal{D}_N^\varepsilon}(Z_N)\, dx_{s+1} \cdots dv_N.
$$

## Depends on

- [Hard-sphere phase space, collision law and pathological trajectories](recollision-geometry-and-pseudotrajectories/hard-sphere-phase-space-and-collision-dynamics.md)
- [Pathological hard-sphere trajectories have measure zero](recollision-geometry-and-pseudotrajectories/hard-sphere-pathological-trajectories-are-negligible.md), for the full-measure set on which the flow is defined

## Proof depends on

- [Elastic Boltzmann collision operator](../../../Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/elastic-boltzmann-collision-operator.md): involution and unit Jacobian of elastic velocity reflection
- [Pushforward of Haar measure by an invertible linear map](../../../Analysis/harmonic-analysis/modulation-spaces-and-uncertainty/linear-pushforward-of-haar-measure.md): velocity reversal $R$ preserves Lebesgue measure, for the full measure of $\mathcal{G}_N^\varepsilon$

## Expansion

A good expansion adds pages for the time reversibility of $\Psi_N^t$ and for the invariance of Lebesgue measure under $\Psi_N^t$, as stated above.

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, Zurich Lectures in Advanced Mathematics, EMS, 2013, [doi:10.4171/129](https://doi.org/10.4171/129) (not read; unverified); read in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>, whose numbering is used here: Section 4.1 (the dynamics (4.1.1)–(4.1.2), Proposition 4.1.1, and the invariance of the measure under the flow, stated in the proof of Proposition 4.1.1 (p. 28)), Section 4.2 (the Liouville equation (4.2.1) and the marginals (4.2.2)), the transport form (4.3.5) (p. 32), and Remark 2.2.1 (p. 13) for the reversibility of the microscopic dynamics; the full measure of $\mathcal{G}_N^\varepsilon$ is derived here from Proposition 4.1.1.
- R. K. Alexander, *The Infinite Hard Sphere System*, Ph.D. thesis, University of California, Berkeley, 1975 (not read; unverified).
- C. Cercignani, R. Illner, and M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer, 1994, Chapter 2, §2.2, [doi:10.1007/978-1-4419-8524-8](https://doi.org/10.1007/978-1-4419-8524-8) (not read; unverified).
