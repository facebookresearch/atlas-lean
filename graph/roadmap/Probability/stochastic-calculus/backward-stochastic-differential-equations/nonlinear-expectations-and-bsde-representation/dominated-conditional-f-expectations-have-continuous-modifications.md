# Dominated conditional F-expectations have continuous modifications

Let $B$ be a real Brownian motion, $(\mathcal{F}_t)$ its augmented filtration and $T > 0$. For $\mu > 0$ let $\mathcal{E}_\mu$ denote the [g-expectation](g-expectation.md) of the driver $g(t, y, z) = \mu |z|$. Given $\mu > 0$, an [$\mathcal{F}$-expectation](filtration-consistent-nonlinear-expectations.md) $\mathcal{E}$ on $L^2(\Omega, \mathcal{F}_T, P)$ is *dominated by $\mathcal{E}_\mu$* if

$$
\mathcal{E}[X + \eta] - \mathcal{E}[X] \le \mathcal{E}_\mu[\eta] \quad \text{for all } X, \eta \in L^2(\Omega, \mathcal{F}_T, P),
$$

and it is *translation invariant* if $\mathcal{E}[X + \eta \mid \mathcal{F}_t]$ $= \mathcal{E}[X \mid \mathcal{F}_t] + \eta$ for all $t$, all $X \in L^2(\Omega, \mathcal{F}_T, P)$ and all $\eta \in L^2(\Omega, \mathcal{F}_t, P)$.

**Theorem.** Let $\mathcal{E}$ be an $\mathcal{F}$-expectation that is dominated by $\mathcal{E}_\mu$ for some $\mu > 0$ and translation invariant. Then for every $X \in L^2(\Omega, \mathcal{F}_T, P)$ the process $\mathcal{E}[X \mid \mathcal{F}_t]$, $t \in [0, T]$, has a modification with almost surely continuous paths; in particular every $\mathcal{E}$-martingale has a continuous modification.

## Depends on

- [g-expectation](g-expectation.md): $\mathcal{E}_\mu$.
- [Filtration-consistent nonlinear expectations](filtration-consistent-nonlinear-expectations.md): $\mathcal{F}$-expectations, their conditional expectations and $\mathcal{E}$-martingales.

## Proof depends on

- [Translation-invariant dominated F-expectations are g-expectations](translation-invariant-dominated-f-expectations-are-g-expectations.md): $\mathcal{E} = \mathcal{E}_g$ for a driver $g$ not depending on $y$.
- [Basic properties of g-expectations](basic-properties-of-g-expectations.md): $\mathcal{E}_g$ is an $\mathcal{F}$-expectation whose conditional expectations are the conditional g-expectations (part 3).
- [Uniqueness of the conditional F-expectation](../../nonlinear-expectation/ae-eq-of-forall-indicator-eq.md): hence $\mathcal{E}[X \mid \mathcal{F}_t] = \mathcal{E}_g[X \mid \mathcal{F}_t]$ almost surely for every $t$.
- [Existence and uniqueness for BSDEs with Lipschitz generators](../bsde-exists-unique.md): the solution $Y$ of the backward equation with terminal value $X$, whose value $Y_t$ is $\mathcal{E}_g[X \mid \mathcal{F}_t]$, has almost surely continuous paths.

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172> (not read; unverified): Lemma 2.1 and condition (2.5) (translation invariance of $\mathcal{E}_g$ exactly when $g$ does not depend on $y$), Lemma 3.2, Section 4 (Definition 4.1, Remark 4.1, Lemma 4.2, Remark 4.2 and condition (4.4)), Lemmas 5.2 and 5.4, and Theorem 7.1 with its proof. The source allows a $d$-dimensional Brownian motion; this page states the case $d = 1$.
