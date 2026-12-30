# Translation-invariant dominated F-expectations are g-expectations

Let $B$ be a real Brownian motion, $(\mathcal{F}_t)$ its augmented filtration and $T > 0$. For $\mu > 0$ let $\mathcal{E}_\mu$ denote the [g-expectation](g-expectation.md) of the driver $g(t, y, z) = \mu |z|$. Given $\mu > 0$, an [$\mathcal{F}$-expectation](filtration-consistent-nonlinear-expectations.md) $\mathcal{E}$ on $L^2(\Omega, \mathcal{F}_T, P)$ is *dominated by $\mathcal{E}_\mu$* if

$$
\mathcal{E}[X + \eta] - \mathcal{E}[X] \le \mathcal{E}_\mu[\eta] \quad \text{for all } X, \eta \in L^2(\Omega, \mathcal{F}_T, P),
$$

and it is *translation invariant* if $\mathcal{E}[X + \eta \mid \mathcal{F}_t]$ $= \mathcal{E}[X \mid \mathcal{F}_t] + \eta$ for all $t$, all $X \in L^2(\Omega, \mathcal{F}_T, P)$ and all $\eta \in L^2(\Omega, \mathcal{F}_t, P)$.

**Theorem.** Let $\mathcal{E}$ be an $\mathcal{F}$-expectation that is dominated by $\mathcal{E}_\mu$ for some $\mu > 0$ and translation invariant. Then there is a unique driver $g = g(\omega, t, z)$ not depending on $y$ such that $\mathcal{E}[X] = \mathcal{E}_g[X]$ for all $X \in L^2(\Omega, \mathcal{F}_T, P)$, and this driver satisfies $|g(t, z)| \le \mu |z|$.

Conversely, a g-expectation whose driver does not depend on $y$ is an $\mathcal{F}$-expectation, translation invariant and dominated by $\mathcal{E}_\mu$, where $\mu$ is the constant in the driver's Lipschitz condition ([Basic properties of g-expectations](basic-properties-of-g-expectations.md), parts 3 to 5). So the translation-invariant nonlinear expectations that are dominated by some $\mathcal{E}_\mu$ are exactly the g-expectations whose driver does not depend on $y$, and the dynamics of such an expectation are those of a backward stochastic differential equation. For $\mathcal{F}$-expectations that are not dominated, see the example after the domination condition (4.1) in Section 4 of the source.

## Depends on

- [g-expectation](g-expectation.md): drivers, $\mathcal{E}_g$ and $\mathcal{E}_\mu$.
- [Filtration-consistent nonlinear expectations](filtration-consistent-nonlinear-expectations.md): $\mathcal{F}$-expectations and their conditional expectations.

## Proof depends on

- [Decomposition of F-expectation supermartingales](decomposition-of-f-expectation-supermartingales.md): the increasing process $A^z$ that makes $Y^z + A^z$ an $\mathcal{E}$-martingale.
- [Brownian martingale representation theorem](../brownian-martingale-representation.md): the integrand $z$ in Lemma 5.3 of the source. That page is stated on the canonical space with the natural filtration; it applies to $B$ through the law of $B$ on $C([0, T])$, and to the [augmented filtration](../is-augmented-brownian-filtration.md) because every variable measurable for it agrees almost surely with one measurable for the natural filtration.
- [Existence and uniqueness for BSDEs with Lipschitz generators](../bsde-exists-unique.md): solving the equations that define the candidate driver and the comparison processes.
- [Comparison theorem for one-dimensional BSDEs](../bsde-comparison.md): monotonicity of $\mathcal{E}_g$ and the bounds $\mathcal{E}_{-\mu} \le \mathcal{E} \le \mathcal{E}_\mu$ on conditional increments.
- [Itô's formula](../../it-s-formula/ito-formula.md): the $L^2$ estimate $E[\mathcal{E}_\mu[X \mid \mathcal{F}_t]^2]$ $\le e^{\mu^2 (T - t)} E[X^2]$.
- [Girsanov's theorem for bounded progressive drift](../../it-s-formula/girsanov-theorem-for-bounded-progressive-drift.md): continuity of $\mathcal{E}_g$ in $L^{1 + \varepsilon}$ by writing it as an expectation under an equivalent measure.

## Expansion

A sound expansion gives this page the following prerequisite as a page it links.

- Downcrossing inequality for $\mathcal{E}_g$-supermartingales and the resulting càdlàg modification (Coquet et al., Proposition 2.6 and Lemma 5.2).

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172> (not read; unverified): Lemma 2.1 and condition (2.5) (translation invariance of $\mathcal{E}_g$ exactly when $g$ does not depend on $y$), Lemma 3.2, Section 4 (Definition 4.1, Remark 4.1, Lemma 4.2, Remark 4.2 and condition (4.4)), Lemmas 5.2 and 5.4, and Theorem 7.1 with its proof. The source allows a $d$-dimensional Brownian motion; this page states the case $d = 1$.
