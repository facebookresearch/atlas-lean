# Correlation functions of the canonical ensemble of classical particles

The canonical Gibbs measure of $N$ classical particles with a pair potential, confined to a bounded domain at temperature $T > 0$, and its $k$-point correlation functions, obtained by integrating out all but $k$ of the particles.

Let $d \ge 1$, and let $V$ be a pair potential: a function of the distance between two particles, with values in $\mathbb{R} \cup \{+\infty\}$. For $N \ge 1$, the energy of $N$ particles at positions $x_1, \dots, x_N \in \mathbb{R}^d$ is

$$
E_N(x_1, \dots, x_N) = \sum_{1 \le i < j \le N} V(|x_i - x_j|).
$$

Let $\Omega \subset \mathbb{R}^d$ be a bounded domain and $T > 0$ a temperature with $0 < \int_{\Omega^N} e^{-E_N/T} \, dx_1 \cdots dx_N < \infty$, where $e^{-\infty} = 0$. The canonical Gibbs measure of $N$ particles in $\Omega$ is the probability density on $\Omega^N$

$$
P_{\Omega, N, T}(x_1, \dots, x_N) = \frac{e^{-E_N(x_1, \dots, x_N)/T}}{\int_{\Omega^N} e^{-E_N(y_1, \dots, y_N)/T} \, dy_1 \cdots dy_N}.
$$

For $1 \le k \le N$, its $k$-point correlation function is the measure on $\Omega^k$ with density

$$
\mu^{(k)}_{\Omega, N, T}(x_1, \dots, x_k) = \frac{N!}{(N - k)!} \int_{\Omega^{N - k}} P_{\Omega, N, T}(x_1, \dots, x_k, y_{k+1}, \dots, y_N) \, dy_{k+1} \cdots dy_N.
$$

## Remarks

- The source writes the domain of the integral defining $\mu^{(k)}_{\Omega, N, T}$ as $\Omega^{N-k+1}$; the integral runs over the $N - k$ variables $y_{k+1}, \dots, y_N$, so its domain is $\Omega^{N-k}$.

## Depends on

- [Infinite-volume canonical free-energy function and Gibbs law](../ensembles-and-thermodynamic-limit/ensembles-and-equivalence/canonical-free-energy-and-gibbs-measure.md): the finite-volume canonical Gibbs probability measure, here on $\Omega^N$ with Lebesgue measure, the energy $E_N$ and $\beta = 1/T$
- [Canonical radial Gibbs weight in a finite box](continuum-radial-potentials/canonical-radial-weight.md): the energy as a sum of a radial pair potential over pairs of particles, and its Gibbs weight, zero at infinite energy, here on a bounded domain

## Sources

- X. Blanc and M. Lewin, "The crystallization conjecture: a review", *EMS Surveys in Mathematical Sciences* 2 (2015), 255–306, <https://doi.org/10.4171/EMSS/13>, read in the final arXiv version, <https://arxiv.org/abs/1504.01153v2>: the energy $E_N$ of $N$ particles interacting by pairs through a potential that depends only on their distance (Section 1.1, p. 3), a potential equal to $+\infty$ at short distances (Section 2.8, footnote 4, p. 23), and, in Section 3.1, the canonical Gibbs measure in a bounded domain (equation (47), p. 24) and the $k$-point correlation functions (equation (49), p. 25).
