# Dembo–Peres–Rosen–Zeitouni Hausdorff dimension of planar Brownian thick points

For every $a \in (0, 2]$, the set of $a$-thick points of planar Brownian occupation time almost surely has Hausdorff dimension $2 - a$, and the maximal rescaled disk occupation time converges almost surely to $2$.

Let $(B_t)_{t \ge 0}$ be a standard planar Brownian motion started at $0$ with occupation measure $\mu_\theta$ up to the first exit time $\theta = \inf\{t \ge 0 : |B_t| = 1\}$ from the open unit disk $D(0, 1)$ (or equivalently up to any fixed deterministic time $T \in (0, \infty)$).

1. **Maximal occupation time (Perkins–Taylor conjecture):** Almost surely,

$$
\lim_{\varepsilon \downarrow 0} \sup_{x \in D(0, 1)} \frac{\mu_\theta\bigl(D(x, \varepsilon)\bigr)}{\varepsilon^2 (\log(1/\varepsilon))^2} = 2.
$$

In particular, for every $a > 2$, the $\limsup$-thick point set $\{x \in D(0, 1) : \limsup_{\varepsilon \downarrow 0} \frac{\mu_\theta(D(x, \varepsilon))}{\varepsilon^2 (\log(1/\varepsilon))^2} \ge a\}$ is almost surely empty.

2. **Exact multifractal Hausdorff dimension spectrum:** For every $a \in (0, 2]$, almost surely,

$$
\dim_{\mathcal{H}}\!\left(\left\{x \in D(0, 1) : \lim_{\varepsilon \downarrow 0} \frac{\mu_\theta\bigl(D(x, \varepsilon)\bigr)}{\varepsilon^2 (\log(1/\varepsilon))^2} = a\right\}\right) = 2 - a,
$$

and the same dimension $2 - a$ holds for the $\limsup$-thick point set $\{x \in D(0, 1) : \limsup_{\varepsilon \downarrow 0} \frac{\mu_\theta(D(x, \varepsilon))}{\varepsilon^2 (\log(1/\varepsilon))^2} \ge a\}$. Equivalently, in time coordinates, the set of $a$-thick times $\{t \in [0, \theta] : \lim_{\varepsilon \downarrow 0} \frac{\mu_\theta(D(B_t, \varepsilon))}{\varepsilon^2 (\log(1/\varepsilon))^2} = a\}$ almost surely has Hausdorff dimension $1 - a/2$.

## Expansion

Break this multifractal Hausdorff dimension theorem into intermediate results:

1. **Excursion count tail asymptotics across concentric circles:** Compute the geometric law and exponential tails of the number of planar Brownian excursions $N_x(\varepsilon, r)$ between $\partial D(x, \varepsilon)$ and $\partial D(x, r)$ before $\theta$.
2. **Upper bound via covering and union bound:** Cover $D(0, 1)$ by $O(\varepsilon^{-2})$ disks of radius $\varepsilon$ and bound $\mathbb{P}(\mu_\theta(D(x, \varepsilon)) \ge a \varepsilon^2 (\log(1/\varepsilon))^2) \approx \varepsilon^{a + o(1)}$ to obtain $\dim_{\mathcal{H}}(\mathcal{T}_a) \le 2 - a$ and the upper bound $\le 2$ for the maximal thickness.
3. **Multiscale refinement of the second-moment method (lower bound):** Define perfectly thick points whose excursion counts across intermediate concentric scales $r_k$ stay near the optimal linear profile, decouple pairs of points at their branching scale $r_m \approx |x - y|$, and apply Frostman's energy method to prove $\dim_{\mathcal{H}}(\mathcal{T}_a) \ge 2 - a$.
4. **Reduction from occupation time to circle excursion counts:** Control fluctuations of the sum of i.i.d. excursion occupation times inside $D(x, \varepsilon)$ via large-deviation bounds to match $\mu_\theta(D(x, \varepsilon))$ with the excursion count $N_x(\varepsilon, r_1)$.

## Depends on

- [Thick points of planar Brownian occupation time](thick-points-of-planar-brownian-motion.md)
- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)

## Proof depends on

- [Thick points of planar Brownian occupation time](thick-points-of-planar-brownian-motion.md)
- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)

## Sources

- A. Dembo, Y. Peres, J. Rosen, and O. Zeitouni, *Thick points for planar Brownian motion and the Erdős–Taylor conjecture on random walk*, Acta Math. 186 (2001), 239–270, [Springer](https://doi.org/10.1007/BF02401841), Theorem 1.2 (Equation (1.5)) and Theorem 1.3 (Equations (1.8)–(1.9)).
