# Dyson Brownian motion coupling and discrete parabolic Hölder regularity

Coupling two Dyson Brownian motions with identical driving Brownian motions makes their difference solve the discrete nonlocal parabolic equation $\partial_t \mathbf{v}(t) = -\mathcal{B}(t) \mathbf{v}(t)$, whose solutions satisfy the Bourgade–Erdős–Yau–Yin Hölder oscillation estimate on good times with high probability.

Fix $N \ge 2$ and $\beta \ge 1$, and let $\mathbf{x}(t) = (x_1(t), \dots, x_N(t))$ and $\mathbf{y}(t) = (y_1(t), \dots, y_N(t))$ solve the Dyson Brownian motion SDE

$$
dx_i(t) = \sqrt{\frac{2}{\beta N}}\, dB_t^i + \left(-\frac{1}{2} x_i(t) + \frac{1}{N} \sum_{j \ne i} \frac{1}{x_i(t) - x_j(t)}\right) dt, \qquad 1 \le i \le N,
$$

driven by the **same** $N$-dimensional standard Brownian motion $(B_t^1, \dots, B_t^N)_{t \ge 0}$ (or the free driftless version without $-\frac{1}{2} x_i\, dt$). Define the time-dependent discrete nonlocal operator $(\mathcal{B}(t) \mathbf{v})_i := \sum_{j=1}^N B_{ij}(t)(v_i - v_j)$.

1. **Discrete parabolic difference equation:** Almost surely for all $t > 0$ (where non-collision preserves $x_1(t) < \dots < x_N(t)$ and $y_1(t) < \dots < y_N(t)$), the Brownian noise cancels identically and the coupled difference $w_i(t) := e^{t/2}(x_i(t) - y_i(t))$ (or $x_i(t) - y_i(t)$ in the driftless case) solves $\partial_t \mathbf{w}(t) = -\mathcal{B}(t) \mathbf{w}(t)$ with symmetric positive conductances

    $$
    B_{ij}(t) := \frac{1}{N\bigl(x_i(t) - x_j(t)\bigr)\bigl(y_i(t) - y_j(t)\bigr)} > 0, \qquad i \ne j.
    $$

    In particular, the maximum principle holds: $\max_{1 \le i \le N} |w_i(t)|$ is nonincreasing in $t$.

2. **Discrete parabolic Hölder regularity (Bourgade–Erdős–Yau–Yin, Section 3, Lemma 3.6):** Fix $\tau_0 \in [0, 1/4]$, set $t_0 := N^{-\tau_0}/2$, fix $t \ge t_0$ and a small constant $0 < \mathfrak{a} < 1 - \tau_0$, set $\ell_1 := t N^{-\mathfrak{a}}$, and for $|z| < 2$ define $\Xi_z(\ell_1) := \{(j, k) : 1 \le j, k \le N,\; |\gamma_j - z| \le \ell_1,\; |\gamma_k - z| \le \ell_1\}$. Consider $\partial_t \mathbf{v}(t) = -\mathcal{B}(t) \mathbf{v}(t)$ on $[t_{\mathrm{in}}, t_{\mathrm{end}}]$ with the conductances $B_{ij}(s)$ of two coupled regularized Dyson Brownian motions (Bourgade–Erdős–Yau–Yin, equation (3.14)), assumed to satisfy, on an event $\mathcal{F}$, the bounds of Bourgade–Erdős–Yau–Yin, equations (3.38)–(3.40):

    $$
    \left|B_{ij}(s) - \frac{1}{N(\gamma_i - \gamma_j)^2}\right| \le \frac{N^{-2/3+\xi}(\hat{i}^{-1/3} + \hat{j}^{-1/3})}{N(\gamma_i - \gamma_j)^3} \quad (|i - j| \ge N^\xi), \qquad B_{ij}(s) \ge \frac{N^{-\xi}}{N(\gamma_i - \gamma_j)^2}, \qquad \mathbb{E}\bigl[\mathbf{1}_{\mathcal{F}} |B_{ij}(s)|\bigr] \le \frac{N^{\rho}}{N |\gamma_i - \gamma_j|^2}.
    $$

    If $\rho > 0$ is sufficiently small depending on $\mathfrak{a}$, then there exist a set of good times $\mathcal{G} \subset [t - t N^{-\mathfrak{a}}, t]$ with $|[t - t N^{-\mathfrak{a}}, t] \setminus \mathcal{G}| \le (t N^{-\mathfrak{a}})^{1/4} N^{-3/4}$, a universal constant $\mathfrak{q} > 0$, and an event $\mathcal{R}_{z, t}$ with $\mathbb{P}(\mathcal{R}_{z, t}) \ge 1 - N^{-\rho}$ such that on $\mathcal{R}_{z, t}$, for all $s \in \mathcal{G}$ and all $(j, k) \in \Xi_z(\ell_1)$,

    $$
    \bigl|v_j(s) - v_k(s)\bigr| \le N^{-\mathfrak{q}\mathfrak{a}}\, \|\mathbf{v}\|_\infty.
    $$

## Depends on

- [Dyson Brownian motion stochastic differential equation](../spectral-laws-and-dyson-bm/dyson-brownian-motion-sde.md)
- [Strong well-posedness and non-collision of Dyson Brownian motion](../spectral-laws-and-dyson-bm/dyson-non-collision-and-matrix-brownian-motion.md)
- [Classical semicircle eigenvalue locations](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md)

## Proof depends on

- [Dyson Brownian motion stochastic differential equation](../spectral-laws-and-dyson-bm/dyson-brownian-motion-sde.md)
- [Strong well-posedness and non-collision of Dyson Brownian motion](../spectral-laws-and-dyson-bm/dyson-non-collision-and-matrix-brownian-motion.md)
- [Classical semicircle eigenvalue locations](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md)
- [Optimal eigenvalue rigidity for generalized Wigner matrices](../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, Comm. Pure Appl. Math. 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624), Section 3, equation (3.14), Lemma 3.6, and equations (3.38)–(3.40).
- L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes in Mathematics 28, American Mathematical Society (2017), [AMS](https://doi.org/10.1090/cln/028).
