# A hard sphere rarely meets two others in a short time

Among the hard-sphere configurations with bounded positions and velocities, those in which some sphere collides with two others within a short time have measure at most a constant times the square of that time.

Let $d \ge 2$, $N \ge 1$, $\varepsilon > 0$, $\rho, R > 0$ and $0 < \delta < \varepsilon/2$. Write a configuration as $Z_N = (X_N, V_N)$ with positions $X_N = (x_1, \dots, x_N)$ and velocities $V_N = (v_1, \dots, v_N)$ in $(\mathbb{R}^d)^N = \mathbb{R}^{dN}$. Let $I$ be the set of initial configurations $Z_N$ in the [hard-sphere phase space](hard-sphere-phase-space-and-collision-dynamics.md) $\mathcal{D}_N^\varepsilon$ with $|X_N| \le \rho$ and $|V_N| \le R$, for the Euclidean norm of $\mathbb{R}^{dN}$, whose trajectory brings some sphere into contact with two different other spheres at times in $[0, \delta]$, at one instant or at two. Then the Lebesgue outer measure of $I$ in $\mathbb{R}^{2dN}$ is at most $C \rho^{d(N-2)} \delta^2$, where $C$ depends only on $d$, $N$, $\varepsilon$ and $R$.

## Depends on

- [Hard-sphere phase space, collision law and pathological trajectories](hard-sphere-phase-space-and-collision-dynamics.md)

## Proof depends on

- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)
- Two steps of the proof, distinct prerequisites with no page here; see `## Expansion`.

## Expansion

A good expansion adds a page for each of two steps that the source's proof uses without proving them:

- collisions conserve the kinetic energy, so the speeds stay at most $R$;
- the bound $C \rho^{d(N-2)} \delta^2$ on the Lebesgue measure of the set of configurations with $|X_N| \le \rho$ and $|V_N| \le R$ in which some sphere has two other spheres at distances in $[\varepsilon, \varepsilon + 2R\delta]$.

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, Zurich Lectures in Advanced Mathematics, EMS, 2013, [doi:10.4171/129](https://doi.org/10.4171/129) (not read; unverified); read in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>, whose numbering is used here: Section 4.1, Lemma 4.1.1 and its proof (p. 28). The source writes $|I|$ for the measure of $I$; this page states the bound for the outer measure, which needs no measurability of $I$.
