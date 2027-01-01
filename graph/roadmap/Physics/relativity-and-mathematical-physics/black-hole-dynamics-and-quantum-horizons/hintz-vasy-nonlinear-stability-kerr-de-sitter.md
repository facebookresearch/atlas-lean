# Hintz–Vasy global nonlinear stability of slowly rotating Kerr–de Sitter black holes

The slowly rotating Kerr–de Sitter black holes are nonlinearly stable solutions of the Einstein vacuum equations with positive cosmological constant: small perturbations of their initial data evolve to solutions that converge exponentially fast to a nearby Kerr–de Sitter metric.

Setting: signature $(-,+,+,+)$, units $G=c=1$, Einstein vacuum equations with cosmological constant $\Lambda>0$, $\mathrm{Ric}(g)=\Lambda g$. The Kerr–de Sitter metric with mass $M$ and rotation parameter $a$ is

$$
g_{M,a}=-\frac{\Delta_r}{\varrho^2\beta^2}\left(dt-a\sin^2\theta\,d\phi\right)^2+\frac{\Delta_\theta\sin^2\theta}{\varrho^2\beta^2}\left(a\,dt-(r^2+a^2)\,d\phi\right)^2+\varrho^2\left(\frac{dr^2}{\Delta_r}+\frac{d\theta^2}{\Delta_\theta}\right),
$$

with $\Delta_r=(r^2+a^2)\left(1-\frac{\Lambda r^2}{3}\right)-2Mr$, $\Delta_\theta=1+\frac{\Lambda a^2}{3}\cos^2\theta$, $\varrho^2=r^2+a^2\cos^2\theta$ and $\beta=1+\frac{\Lambda a^2}{3}$; for $a=0$ it is the Schwarzschild–de Sitter metric, non-degenerate when $9\Lambda M^2<1$. The domain of outer communications lies between the event horizon $r=r_e$ and the cosmological horizon $r=r_c$, the two largest positive roots of $\Delta_r$. Initial data $(h,k)$ on a compact spacelike hypersurface $\Sigma_0$ with boundary, extending slightly beyond both horizons, satisfy the constraint equations.

**Theorem (Hintz–Vasy 2018).** Let $\Lambda>0$ and $M_0>0$ with $9\Lambda M_0^2<1$. There exist $a_0>0$, $N\in\mathbb{N}$, $\alpha>0$ and, for each $|a|< a_0$, a constant $\varepsilon>0$ such that the following holds. If $(h,k)$ are smooth constraint-satisfying initial data on $\Sigma_0$ whose distance in $H^N\times H^{N-1}$ from the data induced by $g_{M_0,a}$ is less than $\varepsilon$, then the maximal globally hyperbolic development of $(h,k)$ contains the whole future domain of dependence of $\Sigma_0$, which is diffeomorphic to that of $g_{M_0,a}$; there are parameters $(M_1,a_1)$ close to $(M_0,a)$ and a diffeomorphism $\Psi$, in which the solution satisfies a generalized wave coordinate gauge, such that $\Psi^\ast g-g_{M_1,a_1}=O(e^{-\alpha t_\ast})$ together with all derivatives, where $t_\ast$ is a time function transversal to both horizons.

## Depends on

- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)
- [Einstein constraint equations](../causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)
- [Choquet-Bruhat local well-posedness of the Einstein equations](../causal-hierarchy-and-einstein-cauchy-problem/choquet-bruhat-local-well-posedness.md)

## Proof depends on

- [Choquet-Bruhat–Geroch maximal globally hyperbolic development](../causal-hierarchy-and-einstein-cauchy-problem/choquet-bruhat-geroch-maximal-globally-hyperbolic-development.md)

## Expansion

(1) Describe the Kerr–de Sitter family, its horizons, ergoregions and trapped set, and extend the metric beyond both horizons; (2) formulate the Einstein equations in a generalized harmonic gauge with constraint damping, turning them into a quasilinear wave system; (3) develop Fredholm theory for the linearized operator on spaces with exponential weights, using microlocal radial point estimates at the horizons and estimates at the normally hyperbolic trapped set; (4) analyze the resonances (quasinormal modes) of the linearized gauged Einstein operator, proving linear mode stability of Schwarzschild–de Sitter and its persistence for small $a$, so that the only non-decaying resonances are linearized changes of parameters and pure gauge modes; (5) prove linear stability with exponential decay modulo these finite-dimensional contributions; (6) solve the nonlinear problem by a Nash–Moser iteration that accounts for the loss of derivatives at the trapped set, updating the final black hole parameters and the gauge at each step.

## Sources

- P. Hintz and A. Vasy, The global non-linear stability of the Kerr–de Sitter family of black holes, Acta Mathematica 220 (2018), no. 1, 1–206.
