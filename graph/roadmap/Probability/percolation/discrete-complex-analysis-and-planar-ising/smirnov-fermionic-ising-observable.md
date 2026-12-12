# Smirnov's fermionic Ising observables on critical isoradial domains

On a finite simply connected Dobrushin domain of a critical isoradial graph, Smirnov's FK-Ising and spin-Ising fermionic observables weight exploration interfaces or low-temperature domain walls from a boundary edge $a_\delta$ to a medial edge $z$ by the complex half-winding factor $e^{-\frac{i}{2}\mathrm{wind}(\gamma)}$.

Let $(\Omega_\delta; a_\delta, b_\delta)$ be a finite simply connected discrete Dobrushin domain on a $\delta$-isoradial graph $G$ ($\delta > 0$) with dual $G^*$, rhombus half-angles $\theta_e \in (0, \pi/2)$, and two marked boundary medial edges $a_\delta, b_\delta$ partitioning $\partial \Omega_\delta$ into two boundary arcs $\partial_{a_\delta b_\delta}$ and $\partial_{b_\delta a_\delta}$. Set the **critical Z-invariant Ising weights**

$$
x_e := e^{-2\beta J_e} = \tan\!\left(\frac{\theta_e}{2}\right) \in (0, 1),
$$

which on the square lattice ($\theta_e = \pi/4$) equal $\sqrt{2} - 1$, corresponding to the Kramers–Wannier critical inverse temperature $\sinh(2\beta_c) = 1$. Every interior medial vertex of the medial graph $\diamondsuit(G)^*$ has degree $4$, so interfaces and domain walls are resolved unambiguously on medial edges.

1. **FK-Ising ($q = 2$) fermionic observable:** Equip the primal graph $G$ in $\Omega_\delta$ with the critical $q = 2$ Fortuin–Kasteleyn random-cluster measure whose primal edge weights $y_e := p_e/(1 - p_e)$ are Kramers–Wannier dual to the face-spin FK weights $y_e^* = (1 - x_e)/x_e = e^{2\beta J_e} - 1$ (so $y_e y_e^* = 2$), namely

$$
\frac{p_e}{1 - p_e} = y_e = \frac{2 x_e}{1 - x_e} = \frac{\sqrt{2}\sin(\theta_e/2)}{\sin(\pi/4 - \theta_e/2)} > 0,
$$

which equals $\sqrt{2}$ on the square lattice ($\theta_e = \pi/4$), with wired boundary conditions on $\partial_{b_\delta a_\delta}$ and free boundary conditions on $\partial_{a_\delta b_\delta}$. Let $\gamma$ be the unique simple medial exploration interface separating the wired primal cluster from the free dual cluster from $a_\delta$ to $b_\delta$. For each medial edge $z$ of $\Omega_\delta$, the **FK-Ising fermionic observable** is

$$
F_{\Omega_\delta}^{\mathrm{FK}}(z) := \mathbb{E}_{\Omega_\delta}^{\mathrm{FK}}\!\left[\mathbf{1}_{\{z \in \gamma\}}\, e^{-\frac{i}{2}\,\mathrm{wind}(\gamma(a_\delta \to z))}\right],
$$

where $\mathrm{wind}(\gamma(a_\delta \to z))$ is the total turning angle of $\gamma$ from $a_\delta$ to $z$.

2. **Spin-Ising fermionic observable:** Equip the faces $V(G^*)$ of $\Omega_\delta$ with the critical ferromagnetic Ising model at couplings $x_e = e^{-2\beta J_e} = \tan(\theta_e/2)$ and Dobrushin spin boundary conditions ($+$ along $\partial_{b_\delta a_\delta}$ and $-$ along $\partial_{a_\delta b_\delta}$). In the low-temperature domain-wall expansion on primal edges of $G$, let $\mathcal{C}(a_\delta, z)$ denote the set of edge configurations consisting of disjoint simple loops and a single path $\gamma$ from $a_\delta$ to a medial edge $z$ (resolved on the $4$-regular medial graph), and let $Z_{\mathrm{spin}}(a_\delta, b_\delta) := \sum_{\omega \in \mathcal{C}(a_\delta, b_\delta)} \prod_{e \in \omega} x_e > 0$ be the Dobrushin domain-wall partition function. The **spin-Ising fermionic observable** is

$$
F_{\Omega_\delta}^{\mathrm{spin}}(z) := \frac{1}{Z_{\mathrm{spin}}(a_\delta, b_\delta)} \sum_{\omega \in \mathcal{C}(a_\delta, z)} \left(\prod_{e \in \omega} x_e\right) e^{-\frac{i}{2}\,\mathrm{wind}(\gamma(\omega))}.
$$

## Depends on

- [Spin-holomorphic (s-holomorphic) functions on isoradial graphs](s-holomorphic-functions-on-isoradial-graphs.md)
- [Dual high-temperature expansion proportional to the partition function](../../../StatisticalMechanics/exact-solutions/kramers-wannier-duality/dual-contour-matching.md)
- [Kramers-Wannier critical point](../../../StatisticalMechanics/exact-solutions/onsager-s-solution-of-the-two-dimensional-ising/the-critical-point-of-the-square-lattice-ising-m/ons-beta-c-sinh.md)
- [First marginal of the Edwards-Sokal coupling](../../../StatisticalMechanics/random-cluster-model/edwards-sokal-coupling-and-the-fk-representation/the-edwards-sokal-coupling/edwards-sokal-first-marginal.md)

## Proof depends on

- [Spin-holomorphic (s-holomorphic) functions on isoradial graphs](s-holomorphic-functions-on-isoradial-graphs.md)
- [Dual high-temperature expansion proportional to the partition function](../../../StatisticalMechanics/exact-solutions/kramers-wannier-duality/dual-contour-matching.md)
- [First marginal of the Edwards-Sokal coupling](../../../StatisticalMechanics/random-cluster-model/edwards-sokal-coupling-and-the-fk-representation/the-edwards-sokal-coupling/edwards-sokal-first-marginal.md)

## Sources

- S. Smirnov, *Conformal invariance in random cluster models. I. Holomorphic fermions in the Ising model*, Ann. of Math. (2) 172 (2010), 1435–1467, [Annals of Mathematics](https://doi.org/10.4007/annals.2010.172.1435), Sections 2 and 4.
- D. Chelkak and S. Smirnov, *Universality in the 2D Ising model and conformal invariance of fermionic observables*, Invent. Math. 189 (2012), 515–580, [Springer](https://doi.org/10.1007/s00222-011-0371-2), Sections 2.1 and 2.2.
