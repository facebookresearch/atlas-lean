# Helicity modulus and spin-wave stiffness of the XY model

The helicity modulus $\Upsilon(\beta)$ measures the second-order free-energy response of an $O(2)$ spin system to an infinitesimal uniform twist $\alpha$ across a periodic box, characterizing superfluid stiffness.

Let $d \ge 1$, $L \ge 2$, and consider the nearest-neighbor XY model on the periodic torus $\mathbb{T}_L^d$ at inverse temperature $\beta > 0$. For a twist angle $\alpha \in \mathbb{R}$ applied along the first coordinate direction $e_1$, define the twisted Hamiltonian

$$
H_L(\theta; \alpha) = -\sum_{x \in \mathbb{T}_L^d} \Big[\cos\Big(\theta_{x + e_1} - \theta_x - \frac{\alpha}{L}\Big) + \sum_{j=2}^{d} \cos(\theta_{x + e_j} - \theta_x)\Big],
$$

with partition function $Z_L(\beta; \alpha)$ and free energy per site $f_L(\beta; \alpha) = -(\beta L^d)^{-1} \log Z_L(\beta; \alpha)$.

The finite-volume *helicity modulus* (or *spin-wave stiffness*) is

$$
\Upsilon_L(\beta) = L^2 \left.\frac{\partial^2 f_L(\beta; \alpha)}{\partial \alpha^2}\right|_{\alpha = 0} = \frac{1}{L^d} \Big\langle \sum_{x} \cos(\Delta_1 \theta_x) \Big\rangle_{L;\beta} - \frac{\beta}{L^d} \Big\langle \Big(\sum_{x} \sin(\Delta_1 \theta_x)\Big)^2 \Big\rangle_{L;\beta},
$$

where $\Delta_1 \theta_x = \theta_{x + e_1} - \theta_x$. The infinite-volume helicity modulus is $\Upsilon(\beta) = \lim_{L \to \infty} \Upsilon_L(\beta)$ whenever the limit exists.

Because $f_L(\beta; \alpha) \ge f_L(\beta; 0)$ by reflection positivity / Ginibre inequality, $\Upsilon_L(\beta) \ge 0$. In $d = 2$, Nelson–Kosterlitz renormalization-group theory predicts that $\Upsilon(\beta)$ vanishes in the high-temperature disordered phase, is strictly positive throughout the low-temperature BKT phase, and jumps discontinuously by the universal value $\Upsilon(\beta_{\mathrm{BKT}}^+) = 2 / (\pi \beta_{\mathrm{BKT}})$ at the transition.

## Depends on

- [Classical O(N) spin model on Z^d](../mermin-wagner-and-continuous-spins/classical-on-lattice-spin-model.md): classical $O(2)$ nearest-neighbor spin model on $\mathbb{Z}^d$

## Proof depends on

- [Classical O(N) spin model on Z^d](../mermin-wagner-and-continuous-spins/classical-on-lattice-spin-model.md): differentiation of $\log Z_L(\beta;\alpha)$ at $\alpha = 0$

## Background

- [Planar XY and Villain models on Z^2](planar-xy-and-villain-models.md): two-dimensional planar XY and Villain models

## Sources

- M. E. Fisher, M. N. Barber, and D. Jasnow, "Helicity modulus, superfluidity, and scaling in isotropic systems", *Physical Review A* 8 (1973), 1111–1124, §II, [doi:10.1103/PhysRevA.8.1111](https://doi.org/10.1103/PhysRevA.8.1111).
- D. R. Nelson and J. M. Kosterlitz, "Universal jump in the superfluid density of two-dimensional superfluids", *Physical Review Letters* 39 (1977), 1201–1205, [doi:10.1103/PhysRevLett.39.1201](https://doi.org/10.1103/PhysRevLett.39.1201).
