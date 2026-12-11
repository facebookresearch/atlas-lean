# Classical O(N) spin model on Z^d

The classical $O(N)$ spin model on $\mathbb{Z}^d$ ($N \ge 2$) places unit vectors $S_x \in \mathbb{S}^{N-1}$ at lattice sites with rotationally invariant ferromagnetic pair couplings $-J_{xy}\, S_x \cdot S_y$ and finite-volume Gibbs specifications.

Let $d \ge 1$ and $N \ge 2$ (with $N = 2$ the XY / plane-rotator model and $N = 3$ the classical Heisenberg model). Take the single-spin space $E = \mathbb{S}^{N-1} = \{v \in \mathbb{R}^N : \|v\|_2 = 1\}$ equipped with its normalized $O(N)$-invariant surface probability measure $\lambda$ on $\mathbb{S}^{N-1}$, and configuration space $\Omega = (\mathbb{S}^{N-1})^{\mathbb{Z}^d}$.

Let $J : \mathbb{Z}^d \to [0, \infty)$ be a symmetric ($J(-x) = J(x)$, $J(0) = 0$) summable ferromagnetic coupling function ($\sum_{x \in \mathbb{Z}^d} J(x) < \infty$), and let $h \in \mathbb{R}^N$ be an external magnetic field. For any finite $\Lambda \Subset \mathbb{Z}^d$ and boundary configuration $\eta \in \Omega$, the finite-volume Hamiltonian is

$$
H_{\Lambda; h}^{\eta}(S_\Lambda) = -\sum_{\{x, y\} \subset \Lambda} J(x - y)\, S_x \cdot S_y - \sum_{x \in \Lambda, y \notin \Lambda} J(x - y)\, S_x \cdot \eta_y - \sum_{x \in \Lambda} h \cdot S_x.
$$

At inverse temperature $\beta > 0$, the finite-volume Gibbs kernel $\gamma_{\Lambda;\beta,h}(\cdot \mid \eta)$ tilts $\lambda^{\otimes \Lambda}$ by $\exp(-\beta H_{\Lambda;h}^\eta(S_\Lambda)) / Z_{\Lambda;\beta,h}^\eta$. At zero field ($h = 0$), every global rotation $R \in O(N)$ acting diagonally by $(R S)_x = R S_x$ leaves the zero-field interaction invariant, and compact continuity of $S_x \cdot S_y$ ensures the DLR Gibbs set $\mathcal{G}(\gamma_{\beta,0})$ is nonempty.

## Depends on

- [Gibbs specifications and the general DLR equation](../../ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md): general Gibbs specification and DLR equations on $E^{\mathbb{Z}^d}$
- [The finite planar classical O(n) Gibbs law](../../spin-models/classical-on-gibbs-law.md): finite planar $O(n)$ Gibbs law specialized here and extended to $\mathbb{Z}^d$ with boundary conditions

## Proof depends on

- [Gibbs specifications and the general DLR equation](../../ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md): compactness existence of DLR Gibbs states
- [The finite planar classical O(n) Gibbs law](../../spin-models/classical-on-gibbs-law.md): normalized sphere reference measure and inner-product interaction

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 9, §9.1, [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
- H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., De Gruyter, 2011, Chapter 9, §9.1, [doi:10.1515/9783110250329](https://doi.org/10.1515/9783110250329).
