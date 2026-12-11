# Imry–Ma domain energy-balance argument

Flipping a box of linear size $L$ in a ferromagnetic system with i.i.d. random fields costs domain-wall energy $O(L^{d-1})$ (discrete symmetry) or $O(L^{d-2})$ (continuous symmetry) while gaining random-field energy of order $h L^{d/2}$, predicting lower critical dimensions $d_l = 2$ and $d_l = 4$.

Let $d \ge 1$, $J > 0$, $h > 0$, and let $(g_x)_{x \in \mathbb{Z}^d}$ be i.i.d. standard Gaussian random variables $\mathcal{N}(0, 1)$. Consider a cube $\Lambda_L = \{1, \dots, L\}^d \subset \mathbb{Z}^d$ of volume $|\Lambda_L| = L^d$ and exterior edge boundary size $|\partial_e \Lambda_L| = 2 d L^{d-1}$.

**Heuristic (Imry–Ma, 1975).**

1. (Discrete Ising symmetry, $d_l = 2$.) Under the zero-temperature ferromagnetic Ising Hamiltonian with quenched random field $h g_x$, $H(\sigma) = -J \sum_{\{x, y\}} \sigma_x \sigma_y - h \sum_x g_x \sigma_x$ ($\sigma_x \in \{-1, +1\}$), flipping the uniform $+1$ configuration to $-1$ inside $\Lambda_L$ changes the energy by

$$
\Delta E_{\mathrm{Ising}}(\Lambda_L) = 2 J |\partial_e \Lambda_L| + 2 h \sum_{x \in \Lambda_L} g_x = 4 d J L^{d-1} + 2 h L^{d/2} Z_L,
$$

where $Z_L = L^{-d/2} \sum_{x \in \Lambda_L} g_x \sim \mathcal{N}(0, 1)$. Therefore:
   - for $d = 1$, the random-field scale $L^{1/2}$ dominates the constant wall cost;
   - for $d = 2$, the comparison is marginal: the gain and cost both scale as $L$;
   - for $d \ge 3$, the wall cost of order $L^{d-1}$ dominates the random-field scale $L^{d/2}$, favoring stability of long-range order at small $h/J$.

2. (Continuous $O(N)$ symmetry, $N \ge 2$, $d_l = 4$.) For unit-vector spins $s_x \in S^{N-1}$ with Hamiltonian $H(s) = -J \sum_{\{x,y\}} s_x \cdot s_y - h \sum_x g_x \cdot s_x$ ($g_x \sim \mathcal{N}(0, I_N)$), rotating $s_x$ smoothly from $e_1$ on $\partial \Lambda_L$ to $-e_1$ on the inner half-cube $\Lambda_{L/2}$ across a transition shell of width $\Theta(L)$ costs elastic gradient energy

$$
\Delta E_{\mathrm{el}}(L) \le C_d J L^{d - 2},
$$

whereas the random-field energy gain in the inner core has standard deviation $c_d h L^{d/2}$. For $d < 4$ the gain $L^{d/2}$ dominates the cost $L^{d-2}$, and at $d = 4$ both scale as $L^2$: this is the Imry–Ma prediction $d_l = 4$ for continuous-symmetry random-field magnets.

## Depends on

- [Disordered elastic manifold Hamiltonian](disordered-elastic-manifold-hamiltonian.md): competition between elastic gradient stiffness and quenched random-field energy

## Proof depends on

- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): Gaussian tail bound for the standardized bulk sum $Z_L \sim \mathcal{N}(0, 1)$

## Sources

- Y. Imry and S.-k. Ma, "Random-Field Instability of the Ordered State of Continuous Symmetry", *Physical Review Letters* 35 (1975), 1399–1401, abstract, [doi:10.1103/PhysRevLett.35.1399](https://doi.org/10.1103/PhysRevLett.35.1399).
- A. Bovier, *Statistical Mechanics of Disordered Systems: A Mathematical Perspective*, Cambridge University Press, 2006, Chapter 7, §7.1, [doi:10.1017/CBO9780511616808](https://doi.org/10.1017/CBO9780511616808).
