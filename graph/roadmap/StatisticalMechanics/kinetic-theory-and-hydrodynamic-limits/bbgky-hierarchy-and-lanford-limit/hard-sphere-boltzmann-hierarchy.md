# Hard-sphere Boltzmann hierarchy

For a hierarchy $F=(f^{(s)})_{s\ge1}$ on $(\mathbb R_x^d\times\mathbb R_v^d)^s$, define the limiting hard-sphere collision operator

$$
\begin{aligned}
(\mathcal C^0_{s,s+1}f^{(s+1)})(Z_s)
={}&\sum_{i=1}^s\int_{\mathbb S^{d-1}\times\mathbb R^d}
\bigl(\omega\cdot(v_{s+1}-v_i)\bigr)_+\\
&\quad\times\left[f^{(s+1)}(Z_s^{i,*},x_i,v_{s+1}^*)
-f^{(s+1)}(Z_s,x_i,v_{s+1})\right]d\omega\,dv_{s+1},
\end{aligned}
$$

where $(v_i^*,v_{s+1}^*)$ are the pre-collisional velocities. If $S_s(t)$ is free transport, the *hard-sphere Boltzmann hierarchy* is the mild system

$$
f^{(s)}(t)=S_s(t)f_0^{(s)}+
\int_0^t S_s(t-\tau)\mathcal C^0_{s,s+1}f^{(s+1)}(\tau)\,d\tau.
$$

Equivalently, with $(\mathbf S(t)G)_s=S_s(t)g_s$ and $(\mathbf C^0G)_s=\mathcal C^0_{s,s+1}g_{s+1}$,

$$
F(t)=\mathbf S(t)F(0)+\int_0^t\mathbf S(t-\tau)\mathbf C^0F(\tau)\,d\tau.
$$

If a hierarchy solution is tensorized, $f^{(s)}(t)=f(t)^{\otimes s}$, then its first factor satisfies the spatially inhomogeneous hard-sphere Boltzmann equation.

## Depends on

- [Boltzmann–Grad scaling limit and propagation of chaos](boltzmann-grad-scaling-and-molecular-chaos.md): hard-sphere collision rule and Boltzmann equation

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, §4.4, equations (4.4.3)–(4.4.6); numbering as in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>.
