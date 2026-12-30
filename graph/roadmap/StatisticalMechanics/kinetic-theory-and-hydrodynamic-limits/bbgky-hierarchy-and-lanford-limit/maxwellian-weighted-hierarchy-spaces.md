# Maxwellian-weighted spaces for particle hierarchies

For $\varepsilon>0$, $s\ge1$, and $\beta>0$, let $E_0(Z_s)=\frac12\sum_{i=1}^s|v_i|^2$ and define the essential-supremum norm

$$
|g_s|_{\varepsilon,s,\beta}
=\operatorname*{ess\,sup}_{Z_s\in\mathcal D_s^\varepsilon}
|g_s(Z_s)|e^{\beta E_0(Z_s)}.
$$

The Banach space $X_{\varepsilon,s,\beta}$ consists of measurable functions with finite norm. For $\varepsilon=0$, $X_{0,s,\beta}$ consists instead of continuous functions on $\mathbb R^{2ds}$ with the ordinary supremum norm weighted by $e^{\beta E_0}$.

For $\mu\in\mathbb R$, define

$$
\|G\|_{\varepsilon,\beta,\mu}
=\sup_s e^{\mu s}|g_s|_{\varepsilon,s,\beta}.
$$

The static sequence space $X_{\varepsilon,\beta,\mu}$ consists of hierarchies with finite norm. For $\varepsilon>0$ this applies to finite BBGKY hierarchies $(g_s)_{1\le s\le N}$; for $\varepsilon=0$ it applies to infinite Boltzmann hierarchies. Given $T>0$ and weight functions $\boldsymbol\beta:[0,T]\to(0,\infty)$ and $\boldsymbol\mu:[0,T]\to\mathbb R$, the time-dependent space $\mathbf X_{\varepsilon,\boldsymbol\beta,\boldsymbol\mu}$ consists of time-continuous hierarchies with

$$
|||G|||_{\varepsilon,\boldsymbol\beta,\boldsymbol\mu}
=\sup_{0\le t\le T}\|G(t)\|_{\varepsilon,\boldsymbol\beta(t),\boldsymbol\mu(t)}<\infty
$$

and $\|G(t)-G(t')\|_{\varepsilon,\boldsymbol\beta(t),\boldsymbol\mu(t)}\to0$ as $t'\to t$.

## Depends on

- [Hard-sphere phase space, collision law and pathological trajectories](recollision-geometry-and-pseudotrajectories/hard-sphere-phase-space-and-collision-dynamics.md): hard-sphere phase spaces $\mathcal D_s^\varepsilon$

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, official revised Chapter 5, Definitions 5.2.1, 5.2.2, and 5.2.4, <https://ems.press/content/book-files/23154>.
