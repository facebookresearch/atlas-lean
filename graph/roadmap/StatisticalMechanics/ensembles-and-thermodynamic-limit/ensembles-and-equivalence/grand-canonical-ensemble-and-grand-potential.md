# Continuum grand-canonical partition function and grand potential

For classical particles in a bounded region $\Lambda \subset \mathbb{R}^d$ interacting via symmetric potentials $U_N$, the grand-canonical partition function sums canonical integrals over all particle numbers $N \ge 0$ weighted by activity $z^N / N!$.

Let $d \ge 1$, let $\Lambda \subset \mathbb{R}^d$ be a bounded Lebesgue-measurable set of positive volume $|\Lambda| > 0$, and let $(U_N)_{N \ge 0}$ be a family of measurable, permutation-invariant configurational interaction energies $U_N : (\mathbb{R}^d)^N \to (-\infty, +\infty]$ with $U_0 = 0$ and $U_1(x) = 0$. Fix inverse temperature $\beta > 0$ and activity (fugacity) $z > 0$ (related to chemical potential $\mu \in \mathbb{R}$ and thermal wavelength $\lambda_\beta > 0$ by $z = \lambda_\beta^{-d} e^{\beta \mu}$, or $z = e^{\beta\mu}$ in purely configurational units).

For each $N \ge 0$, the $N$-particle configurational canonical partition function is

$$
Q_\Lambda(\beta, N) = \frac{1}{N!} \int_{\Lambda^N} e^{-\beta U_N(x_1, \dots, x_N)}\, dx_1 \cdots dx_N,
$$

with $Q_\Lambda(\beta, 0) = 1$ and $e^{-\infty} = 0$. The finite-volume grand-canonical partition function is the power series

$$
\Xi_\Lambda(\beta, z) = \sum_{N=0}^{\infty} z^N Q_\Lambda(\beta, N) \in [1, +\infty].
$$

Whenever $\Xi_\Lambda(\beta, z) < \infty$, the finite-volume grand-canonical probability distribution assigns particle number $N$ probability $z^N Q_\Lambda(\beta, N) / \Xi_\Lambda(\beta, z)$ and conditional configurational density proportional to $e^{-\beta U_N(x)}$ on $\Lambda^N$. The finite-volume grand potential and grand-canonical pressure are

$$
\Omega_\Lambda(\beta, z) = -\frac{1}{\beta} \log \Xi_\Lambda(\beta, z),
\qquad
p_\Lambda(\beta, z) = \frac{1}{\beta |\Lambda|} \log \Xi_\Lambda(\beta, z) = -\frac{\Omega_\Lambda(\beta, z)}{|\Lambda|}.
$$

If the interaction is stable ($U_N \ge -B N$ for a constant $B \ge 0$), then $Q_\Lambda(\beta, N) \le (|\Lambda| e^{\beta B})^N / N!$, so $\Xi_\Lambda(\beta, z) \le \exp(z |\Lambda| e^{\beta B}) < \infty$ for every $z > 0$ and $\beta > 0$.

## Depends on

- [Canonical radial Gibbs weight in a finite box](../../gibbs-states-and-phase-transitions/continuum-radial-potentials/canonical-radial-weight.md): canonical configurational integral $Q_\Lambda(\beta, N)$ with $1/N!$ symmetry factor
- [Grand partition function of a lattice gas](../../spin-models/grand-partition.md): discrete lattice-gas analogue of the grand-canonical partition sum

## Proof depends on

- [Canonical radial Gibbs weight in a finite box](../../gibbs-states-and-phase-transitions/continuum-radial-potentials/canonical-radial-weight.md): configurational integral definition

## Sources

- D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, 1969, Chapter 3, §3.1 and §3.3, [doi:10.1142/4090](https://doi.org/10.1142/4090).
- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 4, §4.1 (lattice-gas analogue), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
