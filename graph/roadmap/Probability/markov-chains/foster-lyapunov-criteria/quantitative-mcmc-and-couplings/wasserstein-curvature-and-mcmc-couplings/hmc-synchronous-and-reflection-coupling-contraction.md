# Bou-Rabee–Eberle–Zimmer Wasserstein contraction for Hamiltonian Monte Carlo

For $C^4$ potentials $U$ with bounded derivatives that are strongly convex outside a compact ball, a combined synchronous and reflection coupling of exact Hamiltonian Monte Carlo yields an explicit dimension-free contraction rate in a concave-modified $W_1$ metric.

Let $U \in C^4(\mathbb{R}^d, \mathbb{R})$ satisfy Bou-Rabee–Eberle–Zimmer Assumption 2.1: (i) $U$ has a local minimum at $0$ with $U(0) = 0$; (ii) the second, third, and fourth derivatives of $U$ are globally bounded, with $L := \sup \|\nabla^2 U\| < \infty$; and (iii) $U$ is strongly convex outside a Euclidean ball of radius $\mathcal{R} \in [0, \infty)$: there exists $K > 0$ such that $\langle \nabla U(x) - \nabla U(y), x - y \rangle \ge K \|x - y\|_2^2$ whenever $\|x - y\|_2 \ge \mathcal{R}$. Fix an integration duration $T > 0$ satisfying

$$
L T^2 \le \min\left(\frac{K}{L}, \, \frac{1}{4}, \, \frac{1}{16 \Lambda}\right),
$$

where $\Lambda := 16 L \mathcal{R}^2$ (taking $1/(16\Lambda) = +\infty$ when $\mathcal{R} = 0$), and let $P_T$ be the exact HMC kernel.

Under the hybrid coupling that applies synchronous momentum coupling when $\|x - y\|_2 \ge R_1$ and reflection-maximal momentum coupling when $\|x - y\|_2 < R_1$ (shifting the momentum by $\gamma(x - y)$ with $\gamma := T^{-1}$ for $\mathcal{R} = 0$ and $\gamma := \min(T^{-1}, (4\mathcal{R})^{-1})$ for $\mathcal{R} > 0$, reflecting on rejection), with $a := T^{-1}$, $R_1 := \frac{5}{2}(\mathcal{R} + T)$, and concave increasing metric $f(r) := \int_0^r \exp(-a \min(s, R_1)) \, ds$ (equivalent to Euclidean distance with constants independent of $d$), every $\mu, \nu \in \mathcal{P}_1(\mathbb{R}^d)$ satisfies

$$
W_f(\mu P_T, \nu P_T) \le (1 - c) \, W_f(\mu, \nu), \qquad c := \frac{1}{10} \min\left(1, \, \frac{1}{2} K T^2 \left(1 + \frac{\mathcal{R}}{T}\right) e^{-\mathcal{R}/(2T)}\right) e^{-2\mathcal{R}/T},
$$

where $W_f$ is the $L^1$-Wasserstein distance for the metric $d_f(x, y) = f(\|x - y\|_2)$ (with an analogous contraction bound for numerical velocity-Verlet HMC at sufficiently small step size $h$).

## Depends on

- [Wasserstein contraction of Markov kernels](wasserstein-contraction-of-markov-kernels.md)
- [Reflection coupling of isotropic Gaussian proposals](reflection-coupling-for-gaussian-proposals.md)
- [Hamiltonian Monte Carlo and the leapfrog transition kernel](hamiltonian-monte-carlo-and-leapfrog-kernel.md)

## Proof depends on

- [Wasserstein contraction of Markov kernels](wasserstein-contraction-of-markov-kernels.md)
- [Exact coalescence probability of reflection-coupled Gaussians](reflection-coupling-maximal-gaussian-coalescence.md)
- [Hamiltonian Monte Carlo and the leapfrog transition kernel](hamiltonian-monte-carlo-and-leapfrog-kernel.md)
- [Symplecticity, volume preservation, and reversibility of Metropolis-adjusted HMC](leapfrog-volume-preservation-and-hmc-reversibility.md)
- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Expansion

Decompose into: (a) a priori stability bounds for the difference of two Hamiltonian trajectories under $L$-smoothness; (b) strict Euclidean contraction of synchronously coupled HMC trajectories when $\|x - y\|_2 \ge R_1$ under asymptotic $K$-strong convexity; (c) one-step coalescence and concave-distance drift under reflection-maximal momentum coupling when $\|x - y\|_2 < R_1$; and (d) explicit construction of the concave metric $f$ matching the two regimes with dimension-free rate $c$.

## Sources

- N. Bou-Rabee, A. Eberle, and R. Zimmer, *Coupling and convergence for Hamiltonian Monte Carlo*, Annals of Applied Probability 30(3) (2020), 1209–1250, Theorems 2.3 and 2.13, [DOI:10.1214/19-AAP1528](https://doi.org/10.1214/19-AAP1528).
