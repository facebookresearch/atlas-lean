# Mermin–Wagner theorem in dimensions d <= 2

For a classical $O(N)$ spin model ($N \ge 2$) on $\mathbb{Z}^d$ with $d \in \{1, 2\}$ and second-moment summable couplings, every infinite-volume zero-field Gibbs state at every $\beta > 0$ is $SO(N)$-invariant, ruling out continuous symmetry breaking.

Let $d \in \{1, 2\}$, $N \ge 2$, and $\beta > 0$. Consider the zero-field classical $O(N)$ model on $\mathbb{Z}^d$ with symmetric ferromagnetic coupling $J : \mathbb{Z}^d \to [0, \infty)$ having finite second moment:

$$
\sum_{x \in \mathbb{Z}^d} \|x\|_2^2\, J(x) < \infty.
$$

(In particular, every finite-range coupling satisfies this condition.)

**Theorem (Mermin–Wagner, 1966; Pfister, 1981).**

1. (Absence of continuous symmetry breaking.) Every infinite-volume zero-field Gibbs measure $\mu \in \mathcal{G}(\gamma_{\beta,0})$ is invariant under every global rotation $R \in SO(N)$: $R \mu = \mu$.

2. (Zero spontaneous magnetization.) For every site $x \in \mathbb{Z}^d$ and every $\mu \in \mathcal{G}(\gamma_{\beta,0})$,

$$
\int_{\Omega} S_x\, d\mu(S) = 0 \in \mathbb{R}^N.
$$

Moreover, if $m(\beta, h)$ denotes the infinite-volume magnetization along a unit vector $\hat{e} \in \mathbb{S}^{N-1}$ under external field $h \hat{e}$ ($h > 0$), then $\lim_{h \downarrow 0} m(\beta, h) = 0$.

The proof chooses the logarithmic cutoff angle profile

$$
\theta_x^{(L)} = \alpha \min\Big(1,\, \max\Big(0,\, 1 - \frac{\log(\|x\|_2 / R)}{\log(L / R)}\Big)\Big)
$$

on $\mathbb{Z}^2$ (which equals $\alpha$ throughout the ball $\|x\|_2 \le R$ and vanishes for $\|x\|_2 \ge L$, with a linear cutoff on $\mathbb{Z}$), whose Dirichlet energy $\sum J(x - y)(\theta_x^{(L)} - \theta_y^{(L)})^2$ is $O(1 / \log(L/R)) \to 0$ as $L \to \infty$, and applies Pfister's relative-entropy bound. In $d = 2$, the finite second-moment hypothesis $\sum \|x\|_2^2 J(x) < \infty$ is sharp for power-law decay: couplings decaying as $|x|^{-2 - \sigma}$ with $0 < \sigma < 2$ can break continuous symmetry at low temperature (Fröhlich–Israel–Lieb–Simon, 1978).

## Depends on

- [Classical O(N) spin model on Z^d](classical-on-lattice-spin-model.md): zero-field classical $O(N)$ model on $\mathbb{Z}^d$
- [Pfister's relative-entropy bound for slowly varying spin rotations](pfister-relative-entropy-symmetry-bound.md): Pfister's Dirichlet-energy relative-entropy bound
- [Gibbs specifications and the general DLR equation](../../ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md): DLR Gibbs state definition $\mathcal{G}(\gamma_{\beta,0})$

## Proof depends on

- [Pfister's relative-entropy bound for slowly varying spin rotations](pfister-relative-entropy-symmetry-bound.md): application to logarithmic (in $d=2$) and linear (in $d=1$) spin-wave angle cutoffs
- [Classical O(N) spin model on Z^d](classical-on-lattice-spin-model.md): second-moment summability bound on the discrete Dirichlet energy

## Sources

- N. D. Mermin and H. Wagner, "Absence of ferromagnetism or antiferromagnetism in one- or two-dimensional isotropic Heisenberg models", *Physical Review Letters* 17 (1966), 1133–1136, [doi:10.1103/PhysRevLett.17.1133](https://doi.org/10.1103/PhysRevLett.17.1133).
- N. D. Mermin, "Absence of ordering in certain classical systems", *Journal of Mathematical Physics* 8 (1967), 1061–1064, [doi:10.1063/1.1705316](https://doi.org/10.1063/1.1705316).
- C.-E. Pfister, "On the symmetry of the Gibbs states in two-dimensional lattice systems", *Communications in Mathematical Physics* 79 (1981), 181–188, Theorem 3.1, [doi:10.1007/BF01942060](https://doi.org/10.1007/BF01942060).
- J. Fröhlich, R. Israel, E. H. Lieb, and B. Simon, "Phase transitions and reflection positivity. I. General theory and long range lattice models", *Communications in Mathematical Physics* 62 (1978), 1–34, [doi:10.1007/BF01940327](https://doi.org/10.1007/BF01940327).
- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Theorem 9.2, [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
