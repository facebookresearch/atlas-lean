# Collision-tree observables for the BBGKY and Boltzmann hierarchies

Iterating the mild BBGKY and Boltzmann hierarchies writes each $s$-particle marginal as a sum over collision order $k\ge0$. Denote the $k$th Duhamel terms by $f_N^{(s,k)}(t)$ and $f^{(s,k)}(t)$ and, for $\varphi_s\in C_c^0(\mathbb R^{ds})$, define

$$
I_{s,k}(t,X_s)=\int\varphi_s(V_s)f_N^{(s,k)}(t,Z_s)\,dV_s,
\qquad
I_{s,k}^0(t,X_s)=\int\varphi_s(V_s)f^{(s,k)}(t,Z_s)\,dV_s.
$$

Their sums are $I_s$ and $I_s^0$. For an energy cutoff $R>0$, insert $\mathbf1_{E_0(Z_{s+k})\le R^2}$ in the terminal datum. For $\delta>0$, restrict ordered collision times to

$$
\mathcal T_{k,\delta}(t)=\{t>t_1>\cdots>t_k>0:
t_i-t_{i+1}\ge\delta,\ t_0=t,\ t_{k+1}=0\}.
$$

The resulting bounded-energy, time-separated observables are denoted $I_{s,k}^{R,\delta}$ and $I_{s,k}^{0,R,\delta}$.

## Depends on

- [Filtered hard-sphere BBGKY hierarchy](filtered-hard-sphere-bbgky-hierarchy.md): microscopic Duhamel expansion
- [Hard-sphere Boltzmann hierarchy](hard-sphere-boltzmann-hierarchy.md): limiting Duhamel expansion
- [Observable convergence outside collision diagonals](observable-convergence-outside-collision-diagonals.md): test observables

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, Chapter 7, §§7.1–7.4; numbering as in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>.
