# Existence, uniqueness, and Gibbs-kernel form of entropic optimal transport

For bounded continuous cost $c$ on Polish spaces and $\varepsilon > 0$, the entropic optimal transport problem admits a unique minimizer $\pi_\varepsilon$, which is equivalent to $\mu \otimes \nu$ and has Gibbs density $\exp((f_\varepsilon(x) + g_\varepsilon(y) - c(x, y))/\varepsilon)$ for bounded Schrödinger potentials $(f_\varepsilon, g_\varepsilon)$.

**Theorem (Csiszár, 1975; Di Marino–Gerolin, 2020).** Let $X$ and $Y$ be Polish spaces with Borel probability measures $\mu \in \mathcal{P}(X)$ and $\nu \in \mathcal{P}(Y)$, let $c : X \times Y \to [0, \infty)$ be bounded and continuous (more generally, bounded and Borel measurable), and let $\varepsilon > 0$.

1. **Existence and uniqueness:** There exists a unique coupling $\pi_\varepsilon \in \Pi(\mu, \nu)$ attaining $\mathrm{OT}_\varepsilon(\mu, \nu)$.
2. **Bounded Schrödinger potentials and Gibbs-kernel form:** The optimal coupling $\pi_\varepsilon$ is mutually absolutely continuous with $\mu \otimes \nu$, and there exist bounded measurable functions (**Schrödinger potentials**) $f_\varepsilon \in L^\infty(\mu)$ and $g_\varepsilon \in L^\infty(\nu)$, unique $\mu$- and $\nu$-almost everywhere up to the constant gauge shift $(f_\varepsilon + a, g_\varepsilon - a)$ ($a \in \mathbb{R}$) and normalizable to satisfy $\|f_\varepsilon\|_{L^\infty(\mu)}, \|g_\varepsilon\|_{L^\infty(\nu)} \le \tfrac{3}{2}\|c\|_\infty$, such that

$$
\frac{d\pi_\varepsilon}{d(\mu \otimes \nu)}(x, y) = \exp\!\left(\frac{f_\varepsilon(x) + g_\varepsilon(y) - c(x, y)}{\varepsilon}\right) \qquad (\mu \otimes \nu)\text{-a.e.}
$$

**Proof sketch.** Define the Gibbs reference measure $R_\varepsilon$ by $dR_\varepsilon / d(\mu \otimes \nu) = Z_\varepsilon^{-1} e^{-c / \varepsilon}$ where $Z_\varepsilon = \iint e^{-c/\varepsilon}\, d\mu\, d\nu \in (0, 1]$. Then $\int c\, d\pi + \varepsilon D(\pi \,\|\, \mu \otimes \nu) = \varepsilon D(\pi \,\|\, R_\varepsilon) - \varepsilon \log Z_\varepsilon$, reducing EOT to the $I$-projection $\min_{\pi \in \Pi(\mu, \nu)} D(\pi \,\|\, R_\varepsilon)$. Because $\Pi(\mu, \nu)$ is tight (hence weakly compact), convex, and contains $\mu \otimes \nu$ with finite entropy, lower semicontinuity (via the Donsker–Varadhan variational formula) and strict convexity of $D(\cdot \,\|\, R_\varepsilon)$ yield a unique minimizer $\pi_\varepsilon$. For (2), following Di Marino–Gerolin (2020), applying the entropic $(c, \varepsilon)$-transform to any maximizing sequence for the concave dual functional yields a priori $L^\infty$ bounds $\|f_n\|_\infty, \|g_n\|_\infty \le \tfrac{3}{2}\|c\|_\infty$; Banach–Alaoglu compactness produces a unique (up to additive constant) maximizing pair $(f_\varepsilon, g_\varepsilon) \in L^\infty(\mu) \times L^\infty(\nu)$, whose first-order optimality identifies $\pi_\varepsilon = \exp((f_\varepsilon + g_\varepsilon - c)/\varepsilon)(\mu \otimes \nu)$ as the unique primal minimizer and ensures $\pi_\varepsilon \sim \mu \otimes \nu$.

## Depends on

- [Entropically regularized optimal transport problem](entropic-optimal-transport-problem.md)

## Proof depends on

- [Entropically regularized optimal transport problem](entropic-optimal-transport-problem.md)
- [Tightness of transference plans](../monge-kantorovich-existence-theorem/is-tight-measure-set-set-of-is-coupling.md)
- [Donsker–Varadhan variational formula for relative entropy](../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/kl-div-eq-i-sup.md)

## Sources

- S. Di Marino and A. Gerolin, [*An optimal transport approach for the Schrödinger bridge problem and convergence of Sinkhorn algorithm*](https://doi.org/10.1007/s10915-020-01325-7), J. Sci. Comput. 85(2) (2020), Article 27: Theorem 1.2, Theorem 2.8, and Proposition 2.11.
- I. Csiszár, [*I-divergence geometry of probability distributions and minimization problems*](https://doi.org/10.1214/aop/1176996454), Ann. Probab. 3(1) (1975), 146–158: Theorem 2.1 and Theorem 3.1.
- G. Peyré and M. Cuturi, [*Computational Optimal Transport*](https://doi.org/10.1561/2200000073), Found. Trends Mach. Learn. 11(5–6) (2019), 355–607: Section 4.2, Proposition 4.3 (finite discrete case).
