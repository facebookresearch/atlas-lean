# Optimal bulk rigidity for one-cut regular analytic beta-ensembles

For a real-analytic potential with one-cut regular equilibrium density, second derivative bounded below and growth faster than $(2 + \alpha)\log|x|$, and every $\beta > 0$, each point of a one-dimensional $\beta$-ensemble in the bulk lies within $N^{-1+\varepsilon}$ of its classical location, except on an event of probability at most $c_1 e^{-c_2 N^\delta}$.

Let $\beta > 0$ and let $V : \mathbb{R} \to \mathbb{R}$ be real analytic such that, for some $W \ge 0$ and some $\alpha > 0$,

$$
\inf_{x \in \mathbb{R}} V''(x) \ge -2W, \qquad V(x) > (2 + \alpha)\log(1 + |x|) \quad \text{for all sufficiently large } |x|.
$$

Assume that the [equilibrium measure](frostman-variational-characterization-equilibrium-measure.md) $\mu_V$ of $V$, the minimizer of the [weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md) $I_V$, has a density $\rho_V$ supported on a single interval $[A, B]$, and that $V$ is **regular** in the sense of Kuijlaars and McLaughlin, which the source recalls as follows: $\rho_V$ is positive on $(A, B)$, and there are constants $s_A, s_B > 0$ with

$$
\rho_V(t) = s_A \sqrt{t - A}\,\bigl(1 + O(t - A)\bigr) \ \text{ as } t \to A^+, \qquad \rho_V(t) = s_B \sqrt{B - t}\,\bigl(1 + O(B - t)\bigr) \ \text{ as } t \to B^-.
$$

For $N \ge 1$, let $\lambda_1 \le \dots \le \lambda_N$ be the points of the [one-dimensional $\beta$-ensemble](general-one-dimensional-beta-ensemble.md) $\mathbb{P}_{N,\beta,V}$, listed in increasing order, for every $N$ for which its density is integrable. For $1 \le k \le N$, let the **classical location** $\gamma_k$ be defined by $\int_{-\infty}^{\gamma_k} \rho_V(s)\, ds = k/N$.

Then for every $a > 0$ and $\varepsilon > 0$ there are constants $\delta, c_1, c_2 > 0$ such that for every such $N$ and every integer $k$ with $aN \le k \le (1 - a)N$,

$$
\mathbb{P}_{N,\beta,V}\bigl(|\lambda_k - \gamma_k| > N^{-1+\varepsilon}\bigr) \le c_1 e^{-c_2 N^\delta}.
$$

## Depends on

- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [Weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)

## Proof depends on

- [Schwinger–Dyson (loop) equations for one-dimensional beta-ensembles](loop-equations-for-one-dimensional-beta-ensembles.md)
- [One-cut regular equilibrium density and spectral curve](one-cut-regular-equilibrium-density-formula.md)

## Expansion

The source follows the scheme of the uniformly convex case, [Optimal bulk rigidity for beta-ensembles with uniformly convex analytic potential](optimal-bulk-rigidity-for-convex-analytic-beta-ensembles.md), and replaces its uses of convexity. A good expansion links pages for:

1. **Macroscopic rigidity** (1.7): every point lies within any fixed $\varepsilon > 0$ of its classical location except with probability $c_1 e^{-c_2 N}$, which the source derives from large deviations of the empirical measure and of the extreme points (its footnote 2, p. 3).
2. **Linear statistics and the loop equation** (§2.2, Lemma 2.1; §2.3, Lemmas 2.2–2.3): an exponential bound on the fluctuations of $\sum_i \varphi(\lambda_i) - N\int \rho_V \varphi$, and the analysis of the loop equation (2.10) under the regularity assumption.
3. **Convexification** (§3, Lemmas 3.2–3.6, Proposition 3.7): adding to the Hamiltonian the term $(W + 1)\sum_{\alpha \le \ell} X_\alpha^2$ of (3.1) gives a convex measure with the same exponentially small events, whose logarithmic Sobolev inequality (Bakry–Émery) yields the initial estimate at scale $N^{-1/2+\varepsilon}$ (Proposition 3.7).
4. **Multiscale analysis** (§4, Proposition 4.1): accuracy at scale $N^{-1+a}$ implies accuracy at scale $N^{-1+3a/4}$, following §3.3 of Bourgade–Erdős–Yau (2014).

The theorem follows from Proposition 3.7 by iterating Proposition 4.1 (p. 20).

## Sources

- P. Bourgade, L. Erdős and H.-T. Yau, *Bulk universality of general $\beta$-ensembles with non-convex potential*, J. Math. Phys. 53 (2012), no. 9, 095221, [DOI](https://doi.org/10.1063/1.4751478); read in [arXiv:1201.2283v2](https://arxiv.org/abs/1201.2283v2): §1, equations (1.1)–(1.7) and footnote 2, pp. 2–3; Theorem 1.1, p. 4; §§2–4, pp. 4–21.
