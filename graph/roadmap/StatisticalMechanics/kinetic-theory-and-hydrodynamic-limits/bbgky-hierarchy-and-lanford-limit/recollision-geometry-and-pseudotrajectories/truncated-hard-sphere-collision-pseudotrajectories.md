# Truncated hard-sphere collision pseudo-trajectories

Fix a collision order $k$, signs $J=(j_1,\ldots,j_k)\in\{+,-\}^k$, progenitor labels $M=(m_1,\ldots,m_k)$ with $1\le m_i\le s+i-1$, times in $\mathcal T_{k,\delta}(t)$, and collision parameters $(\nu_{s+i},v_{s+i})$. A backward Boltzmann pseudo-trajectory $Z_{s+i}^0$ adjoins particle $s+i$ at $x_{m_i}^0(t_i)$ and applies point hard-sphere scattering when $j_i=+$. The corresponding BBGKY pseudo-trajectory $Z_{s+i}^{\varepsilon}$ adjoins it at $x_{m_i}^{\varepsilon}(t_i)+\varepsilon\nu_{s+i}$ and follows the microscopic hard-sphere flow.

Write $(q)_+=\max(q,0)$ and $(q)_-=\max(-q,0)$. Restrict $V_s$ to $B_R^s\setminus\mathcal M_s(X_s)$ and, at every adjunction, restrict $(\nu_{s+i},v_{s+i})$ to the complement of $\mathcal B_{s+i-1}^{m_i}(Z_{s+i-1}^0(t_i))$. Then the nonpathological Boltzmann observable is

$$
\begin{aligned}
J_{s,k}^{0,R,\delta}(t,J,M)(X_s)
={}&\int_{B_R^s\setminus\mathcal M_s(X_s)}\!dV_s\,\varphi_s(V_s)
\int_{\mathcal T_{k,\delta}(t)}\!dT_k\\
&\times\int_{(\mathbb S^{d-1}\times B_R)\setminus
\mathcal B_s^{m_1}(Z_s^0(t_1))}\!d\nu_{s+1}\,dv_{s+1}\;\cdots\\
&\times\int_{(\mathbb S^{d-1}\times B_R)\setminus
\mathcal B_{s+k-1}^{m_k}(Z_{s+k-1}^0(t_k))}\!d\nu_{s+k}\,dv_{s+k}\\
&\times\prod_{i=1}^k
\bigl((v_{s+i}-v_{m_i}^0(t_i))\cdot\nu_{s+i}\bigr)_{j_i}
\mathbf1_{\{E_0(Z_{s+k}^0(0))\le R^2\}}
f_0^{(s+k)}(Z_{s+k}^0(0)).
\end{aligned}
$$

The BBGKY observable $J_{s,k}^{R,\delta}$ keeps each bad-set domain evaluated on the Boltzmann pseudo-trajectory $Z^0$ as above, but uses $Z^\varepsilon$ in the collision weights, the kinetic energy $E_0(Z_{s+k}^\varepsilon(0))$, and the microscopic datum $f_{0,N}^{(s+k)}$, together with the prefactor

$$
\frac{(N-s)!}{(N-s-k)!}\varepsilon^{k(d-1)}.
$$

At each adjunction its integrand also contains the hard-core exclusion

$$
\prod_{\substack{1\le j\le s+i-1\\j\ne m_i}}
\mathbf1_{\{|x_j^\varepsilon(t_i)-x_{m_i}^\varepsilon(t_i)-\varepsilon\nu_{s+i}|\ge\varepsilon\}}.
$$

## Depends on

- [Collision-tree observables for the BBGKY and Boltzmann hierarchies](../hierarchy-collision-tree-observables.md): $I_{s,k}^{R,\delta}$ and the tree parameters
- [Small initial bad set for backward hard-sphere transport](initial-hard-sphere-free-flow-bad-set.md): $\mathcal M_s(X_s)$
- [Small recollision bad set for adjoining a hard-sphere particle](recollision-bad-set-for-good-hard-sphere-configurations.md): $\mathcal B_k^m$

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, equations (13.2.3) and (13.3.4); numbering as in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>.
