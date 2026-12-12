# F-expectation martingales solve dominated backward equations

Let $B$ be a real Brownian motion with augmented filtration $(\mathcal{F}_t)_{0 \le t \le T}$, let $\mu > 0$, and let $\mathcal{E}$ be an [$\mathcal{F}$-expectation](filtration-consistent-nonlinear-expectations.md) that is *dominated by $\mathcal{E}_\mu$*, $\mathcal{E}[X + \eta] - \mathcal{E}[X] \le \mathcal{E}_\mu[\eta]$ for all $X, \eta \in L^2(\Omega, \mathcal{F}_T, P)$, and *translation invariant*, $\mathcal{E}[X + \eta \mid \mathcal{F}_t]$ $= \mathcal{E}[X \mid \mathcal{F}_t] + \eta$ for all $t$, $X \in L^2(\Omega, \mathcal{F}_T, P)$ and $\eta \in L^2(\Omega, \mathcal{F}_t, P)$; here $\mathcal{E}_\mu$ is the [g-expectation](g-expectation.md) of the driver $\mu |z|$.

**Theorem.** For $X \in L^2(\Omega, \mathcal{F}_T, P)$ let $y(t) = \mathcal{E}[X \mid \mathcal{F}_t]$. There is a pair $(g, z)$ of progressive processes with $E \int_0^T (g(s)^2 + z(s)^2) \, ds < \infty$ and $|g(t)| \le \mu |z(t)|$ such that

$$
y(t) = X + \int_t^T g(s) \, ds - \int_t^T z(s) \, dB_s , \qquad 0 \le t \le T ;
$$

in particular $y$ has continuous paths. If $X' \in L^2(\Omega, \mathcal{F}_T, P)$ and $(g', z')$ is the corresponding pair for $y'(t) = \mathcal{E}[X' \mid \mathcal{F}_t]$, then $|g(t) - g'(t)| \le \mu |z(t) - z'(t)|$.

## Depends on

- [Filtration-consistent nonlinear expectations](filtration-consistent-nonlinear-expectations.md): $\mathcal{F}$-expectations and their conditional expectations.
- [g-expectation](g-expectation.md): the g-expectations $\mathcal{E}_{\pm \mu}$.

## Proof depends on

- [Supermartingales under dominated F-expectations](supermartingales-under-dominated-f-expectations.md): an $\mathcal{E}$-martingale is an $\mathcal{E}_{-\mu}$-supermartingale and an $\mathcal{E}_\mu$-submartingale (part 1).
- [g-supermartingale decomposition](g-supermartingale-decomposition.md): applied to $y$ for the drivers $\mu |z|$ and $-\mu |z|$, which identifies the integrand $z$ and gives the bound on $g$.
- [Conditional domination of F-expectations](conditional-domination-of-f-expectations.md): the two-sided bound by $\mathcal{E}_{\pm \mu}$ for the difference of $y$ and $y'$ (part 3), which gives the last inequality.

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172>; publisher-hosted version of record (Springer): Section 5, Lemma 5.3.
