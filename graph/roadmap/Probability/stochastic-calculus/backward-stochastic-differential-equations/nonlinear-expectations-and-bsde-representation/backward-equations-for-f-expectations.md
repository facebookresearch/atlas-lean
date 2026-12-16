# Backward equations for F-expectations

Let $B$ be a Brownian motion with augmented filtration $(\mathcal{F}_t)_{0 \le t \le T}$, let $\mu > 0$, and let $\mathcal{E}_{\pm\mu}$ be the [g-expectations](g-expectation.md) of the drivers $g(t, y, z) = \pm \mu |z|$. Let $\mathcal{E}$ be an [$\mathcal{F}$-expectation](filtration-consistent-nonlinear-expectations.md) that is *dominated by $\mathcal{E}_\mu$*, $\mathcal{E}[X + \eta] - \mathcal{E}[X] \le \mathcal{E}_\mu[\eta]$ for all $X, \eta \in L^2(\Omega, \mathcal{F}_T, P)$, and *translation invariant*, $\mathcal{E}[X + \eta \mid \mathcal{F}_t]$ $= \mathcal{E}[X \mid \mathcal{F}_t] + \eta$ for all $t$, $X \in L^2(\Omega, \mathcal{F}_T, P)$ and $\eta \in L^2(\Omega, \mathcal{F}_t, P)$. Write $L^2_{\mathcal{F}}(0, T)$ for the space of progressive processes $(X_t)_{0 \le t \le T}$ with $E \int_0^T X_t^2 \, dt < \infty$. Let $f : \Omega \times [0, T] \times \mathbb{R} \to \mathbb{R}$ satisfy $f(\cdot, y) \in L^2_{\mathcal{F}}(0, T)$ for every $y$ and $|f(t, y_1) - f(t, y_2)| \le C_1 |y_1 - y_2|$.

**Theorem.**

1. For every $X \in L^2(\Omega, \mathcal{F}_T, P)$ there is a unique process $Y \in L^2_{\mathcal{F}}(0, T)$ solving (*) below, and $Y$ has continuous paths.
2. (Comparison.) Let $Y'$ solve the same equation with terminal value $X'$ and driver $f(s, y) + \varphi(s)$, $\varphi \in L^2_{\mathcal{F}}(0, T)$. If $X' \ge X$ almost surely and $\varphi \ge 0$ $dP \times dt$-almost everywhere, then $Y' \ge Y$ $dP \times dt$-almost everywhere, with equality if and only if $X' = X$ and $\varphi = 0$.

The equation of part 1 is

$$
Y_t = \mathcal{E}\Big[ X + \int_t^T f(s, Y_s) \, ds \,\Big|\, \mathcal{F}_t \Big], \qquad 0 \le t \le T . \qquad (*)
$$

## Depends on

- [Filtration-consistent nonlinear expectations](filtration-consistent-nonlinear-expectations.md): $\mathcal{F}$-expectations and their conditional expectations.
- [g-expectation](g-expectation.md): $\mathcal{E}_{\pm\mu}$.

## Proof depends on

- [Banach's fixed-point theorem: existence](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md) and [Banach's fixed-point theorem: uniqueness](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md): the solution of the recursive equation as the fixed point of a contraction (part 1).
- [Conditional F-expectations are time-consistent and monotone](conditional-f-expectations-are-time-consistent-and-monotone.md): time consistency, the local property and conditional monotonicity.
- [Conditional domination of F-expectations](conditional-domination-of-f-expectations.md): conditional increments lie between $\mathcal{E}_{-\mu}$ and $\mathcal{E}_\mu$, with the $L^2$ bound.
- The proof uses the prerequisites listed under Expansion.

## Expansion

A sound expansion replaces this node by one result page for each of parts 1–2, each with the hypotheses that part needs, and gives those pages the following prerequisites as pages they link.

- The contraction argument of Lemma 6.1: with conditional domination, the map

    $$
    y \mapsto \mathcal{E}[X + \int_\cdot^T f(s, y_s) \, ds \mid \mathcal{F}_\cdot]
    $$

    is a contraction in a weighted $L^2_{\mathcal{F}}$ norm, which gives part 1.

- Continuity of $t \mapsto \mathcal{E}[X + \int_t^T g(s) \, ds \mid \mathcal{F}_t]$ for $g \in L^2_{\mathcal{F}}(0, T)$ (Lemmas 5.3 and 5.4), which gives continuous paths.
- For part 2, the stopping-time argument of Theorem 6.2: the first time $Y'$ falls below $Y - \delta$ and the next time it catches up, combined with the local property and the comparison of the two equations on that interval.

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172>; publisher-hosted version of record (Springer): Section 6, equation (6.2), Theorem 6.1 with Lemma 6.1, and Theorem 6.2.
