# Hard-sphere motion with elastic reflection

On the [hard-sphere excluded-volume phase space](hard-sphere-excluded-volume-phase-space.md) $\mathcal{D}_N^\varepsilon$, hard-sphere motion is prescribed by free motion between collisions. With $t$ denoting time, the free-motion equations are

$$
\frac{dx_i}{dt}=v_i,
\qquad
\frac{dv_i}{dt}=0,
\qquad 1\le i\le N.
$$

At a binary collision of particles $i$ and $j$ on the boundary $\partial\mathcal{D}_N^\varepsilon$, where $|x_i-x_j|=\varepsilon$, let $v_i^{\mathrm{in}},v_j^{\mathrm{in}}$ be the incoming velocities and $v_i^{\mathrm{out}},v_j^{\mathrm{out}}$ the outgoing velocities. Put

$$
\nu^{i,j}=\frac{x_i-x_j}{|x_i-x_j|}.
$$

For precollisional incoming velocities, characterized by

$$
\nu^{i,j}\cdot(v_i^{\mathrm{in}}-v_j^{\mathrm{in}})<0,
$$

the [elastic reflection law](../../../Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/elastic-boltzmann-collision-operator.md) is

$$
\begin{aligned}
v_i^{\mathrm{in}}
&=v_i^{\mathrm{out}}
-\big(\nu^{i,j}\cdot(v_i^{\mathrm{out}}-v_j^{\mathrm{out}})\big)\nu^{i,j},\\
v_j^{\mathrm{in}}
&=v_j^{\mathrm{out}}
+\big(\nu^{i,j}\cdot(v_i^{\mathrm{out}}-v_j^{\mathrm{out}})\big)\nu^{i,j}.
\end{aligned}
$$

## Depends on

- [Hard-sphere excluded-volume phase space](hard-sphere-excluded-volume-phase-space.md)
- [Elastic Boltzmann collision operator](../../../Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/elastic-boltzmann-collision-operator.md): elastic binary collision law

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, Zurich Lectures in Advanced Mathematics, EMS, 2013, [doi:10.4171/129](https://doi.org/10.4171/129); in the version read: arXiv:1208.5753, section “The $N$-particle flow”, equations labeled `hard-spheres` and `hard-spheres-BC`.
