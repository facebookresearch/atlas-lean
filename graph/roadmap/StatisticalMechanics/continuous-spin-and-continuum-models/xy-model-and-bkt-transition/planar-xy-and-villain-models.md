# Planar XY and Villain models on Z^2

The two-dimensional XY model assigns angles $\theta_x \in (-\pi, \pi]$ with cosine bond weights $\exp(\beta\cos\nabla\theta)$, while the Villain model replaces each bond factor by the periodized Gaussian $\sum_{m\in\mathbb{Z}} \exp(-\frac{\beta}{2}(\nabla\theta - 2\pi m)^2)$.

Let $G = (\Lambda, E_\Lambda)$ be a finite subgraph of $\mathbb{Z}^2$ with edges oriented arbitrarily (writing $d\theta_e = \theta_{e_+} - \theta_{e_-}$ for $e = (e_-, e_+)$), and fix $\beta > 0$. Assign each site $x \in \Lambda$ an angle $\theta_x \in (-\pi, \pi]$ with normalized Haar measure $(2\pi)^{-1} d\theta_x$.

1. **Planar XY (plane-rotator) model.** The finite-volume partition function with free boundary conditions is

$$
Z_\Lambda^{\mathrm{XY}}(\beta) = \int_{(-\pi, \pi]^\Lambda} \prod_{e \in E_\Lambda} \exp\big(\beta \cos(d\theta_e)\big) \prod_{x \in \Lambda} \frac{d\theta_x}{2\pi},
$$

which coincides with the $N = 2$ classical $O(N)$ model under $S_x = (\cos\theta_x, \sin\theta_x)$.

2. **Villain (periodic Gaussian) model.** Replace each bond Boltzmann factor by the Jacobi theta / periodized Gaussian kernel

$$
w_\beta^{\mathrm{V}}(\phi) = \sum_{m \in \mathbb{Z}} \exp\Big(-\frac{\beta}{2}(\phi - 2\pi m)^2\Big) > 0,
$$

yielding the Villain partition function

$$
Z_\Lambda^{\mathrm{V}}(\beta) = \int_{(-\pi, \pi]^\Lambda} \prod_{e \in E_\Lambda} w_\beta^{\mathrm{V}}(d\theta_e) \prod_{x \in \Lambda} \frac{d\theta_x}{2\pi}.
$$

Both models share global $U(1) \cong SO(2)$ rotation symmetry, local $2\pi$-periodicity in each angle, and positive Fourier coefficients $\hat{w}_\beta(n) > 0$ for all $n \in \mathbb{Z}$ (modified Bessel functions $I_n(\beta)$ for XY and $(2\pi\beta)^{-1/2} e^{-n^2/(2\beta)}$ for Villain).

## Depends on

- [Classical O(N) spin model on Z^d](../mermin-wagner-and-continuous-spins/classical-on-lattice-spin-model.md): classical $O(2)$ spin model formulation on $\mathbb{Z}^2$

## Proof depends on

- [Classical O(N) spin model on Z^d](../mermin-wagner-and-continuous-spins/classical-on-lattice-spin-model.md): equivalence of $S_x \cdot S_y$ and $\cos(\theta_x - \theta_y)$

## Sources

- J. Villain, "Theory of one- and two-dimensional magnets with an easy magnetization plane. II. The planar, classical, two-dimensional magnet", *Journal de Physique* 36 (1975), 581–590, [doi:10.1051/jphys:01975003606058100](https://doi.org/10.1051/jphys:01975003606058100).
- J. Fröhlich and T. Spencer, "The Kosterlitz–Thouless transition in two-dimensional abelian spin systems and the Coulomb gas", *Communications in Mathematical Physics* 81 (1981), 527–602, §2, [doi:10.1007/BF01208273](https://doi.org/10.1007/BF01208273).
