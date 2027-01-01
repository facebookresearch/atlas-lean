# Good configurations for backward hard-sphere transport

For $R,c>0$, write

$$
B_R^k=\{V_k\in\mathbb R^{dk}:|V_k|\le R\}.
$$

A $k$-particle phase point $Z_k=(X_k,V_k)$ with $V_k\in B_R^k$ is a *good configuration at separation $c$* when backward free transport never brings two particles closer than $c$:

$$
\mathcal G_k(c)=\left\{Z_k:
|x_i-x_j-\tau(v_i-v_j)|\ge c
\text{ for all }\tau\ge0\text{ and }i\ne j\right\}.
$$

For position separation alone, write

$$
\Delta_s^X(c)=\{X_s:\min_{i<j}|x_i-x_j|\ge c\},
\qquad
\Delta_s(c)=\Delta_s^X(c)\times B_R^s.
$$

When $c>\varepsilon$, a configuration in $\mathcal G_k(c)$ has no collision under the backward microscopic hard-sphere flow, which therefore agrees with free flow. By contrast, $\Delta_s(c)$ records only initial position separation and the velocity cutoff; later bad-set exclusions are what prevent recollisions in collision pseudo-trajectories.

## Depends on

- [Hard-sphere N-particle flow and s-particle marginals](../hard-sphere-dynamics-and-marginals.md): the backward hard-sphere flow
- [Hard-sphere phase space, collision law and pathological trajectories](hard-sphere-phase-space-and-collision-dynamics.md): free transport

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, Definition 12.1.1 and Chapter 13, §13.1; numbering as in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>.
