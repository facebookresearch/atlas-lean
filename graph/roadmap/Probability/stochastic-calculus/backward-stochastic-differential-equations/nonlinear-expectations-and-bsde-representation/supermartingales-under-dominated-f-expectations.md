# Supermartingales under dominated F-expectations

Let $B$ be a Brownian motion with augmented filtration $(\mathcal{F}_t)_{0 \le t \le T}$, let $\mu > 0$, and let $\mathcal{E}_{\pm\mu}$ be the [g-expectations](g-expectation.md) of the drivers $g(t, y, z) = \pm \mu |z|$. Let $\mathcal{E}$ be an [$\mathcal{F}$-expectation](filtration-consistent-nonlinear-expectations.md) that is *dominated by $\mathcal{E}_\mu$*, $\mathcal{E}[X + \eta] - \mathcal{E}[X] \le \mathcal{E}_\mu[\eta]$ for all $X, \eta \in L^2(\Omega, \mathcal{F}_T, P)$, and *translation invariant*, $\mathcal{E}[X + \eta \mid \mathcal{F}_t]$ $= \mathcal{E}[X \mid \mathcal{F}_t] + \eta$ for all $t$, $X \in L^2(\Omega, \mathcal{F}_T, P)$ and $\eta \in L^2(\Omega, \mathcal{F}_t, P)$. Write $L^2_{\mathcal{F}}(0, T)$ for the space of progressive processes $(X_t)_{0 \le t \le T}$ with $E \int_0^T X_t^2 \, dt < \infty$. A process $(\xi_t)$ in $L^2_{\mathcal{F}}(0, T)$ is an *$\mathcal{E}$-martingale* (*supermartingale*, *submartingale*) if $\xi_s = \mathcal{E}[\xi_t \mid \mathcal{F}_s]$ (respectively $\ge$, $\le$) for all $s \le t$, and likewise for $\mathcal{E}_{\pm\mu}$.

**Theorem.**

1. An $\mathcal{E}_\mu$-supermartingale is an $\mathcal{E}$-supermartingale and an $\mathcal{E}_{-\mu}$-supermartingale. An $\mathcal{E}_{-\mu}$-submartingale is an $\mathcal{E}$-submartingale and an $\mathcal{E}_\mu$-submartingale. An $\mathcal{E}$-martingale is an $\mathcal{E}_{-\mu}$-supermartingale and an $\mathcal{E}_\mu$-submartingale.
2. (Optional sampling.) If $(\xi_t)$ is an $\mathcal{E}$-martingale (supermartingale, submartingale) and $\sigma \le \tau$ are stopping times, then $\mathcal{E}[\xi_\tau \mid \mathcal{F}_\sigma] = \xi_\sigma$ (respectively $\le$, $\ge$).

*Proof of part 1.* Given the inequalities $\mathcal{E}_{-\mu}[\xi \mid \mathcal{F}_s]$ $\le \mathcal{E}[\xi \mid \mathcal{F}_s]$ $\le \mathcal{E}_\mu[\xi \mid \mathcal{F}_s]$ for all $\xi \in L^2(\Omega, \mathcal{F}_T, P)$ (from conditional domination), an $\mathcal{E}_\mu$-supermartingale satisfies $\xi_s \ge \mathcal{E}_\mu[\xi_t \mid \mathcal{F}_s]$ $\ge \mathcal{E}[\xi_t \mid \mathcal{F}_s]$ $\ge \mathcal{E}_{-\mu}[\xi_t \mid \mathcal{F}_s]$. The other two statements follow in the same way. $\square$

## Depends on

- [Filtration-consistent nonlinear expectations](filtration-consistent-nonlinear-expectations.md): $\mathcal{F}$-expectations and their conditional expectations.
- [g-expectation](g-expectation.md): $\mathcal{E}_{\pm\mu}$.

## Proof depends on

- [Conditional domination of F-expectations](conditional-domination-of-f-expectations.md): $\mathcal{E}_{-\mu}[\xi \mid \mathcal{F}_s]$ $\le \mathcal{E}[\xi \mid \mathcal{F}_s]$ $\le \mathcal{E}_\mu[\xi \mid \mathcal{F}_s]$ (part 1).
- [Conditional g-expectation at a stopping time](conditional-g-expectation-at-a-stopping-time.md): the stopped conditional processes for the drivers $\pm\mu |z|$ (part 2).
- [Conditional F-expectations are time-consistent and monotone](conditional-f-expectations-are-time-consistent-and-monotone.md): the deterministic-time properties used for finite-valued sampling (part 2).
- [Nonlinear optional sampling at finite-valued stopping times](nonlinear-optional-sampling-at-finite-valued-stopping-times.md): the finite-valued case from which to extend part 2.
- Part 2 uses the prerequisites listed under Expansion.

## Expansion

A sound expansion replaces this node by one result page for each of parts 1–2, each with the hypotheses that part needs, and gives those pages the following prerequisites as pages they link.

- The càdlàg modification from the downcrossing inequality and the extension from finitely-valued to general stopping times (as in Lemma 5.2), for part 2.

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172>; publisher-hosted version of record (Springer): Section 5, Definition 5.1, Lemma 5.1 with its proof, and Lemma 5.5.
