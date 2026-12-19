# Good-event cutoffs for Brownian multiplicative chaos

Use [Jego’s approximations](jego-brownian-multiplicative-chaos-measure.md) for Brownian motion from $x_0$ stopped at its exit time $\tau$ from a bounded simply connected domain $D$. Fix $0<\gamma<2$, an upper slope $\widehat\gamma>\gamma$, $M>0$, and $\varepsilon_0=e^{-p_0}$ for an integer $p_0\ge1$. For $0<\varepsilon\le\varepsilon_0$ write $\bar r=\min\{e^{-p}:p\in\mathbb N,\ p\ge1,\ e^{-p}\ge r\}$ for $r\in[\varepsilon,\varepsilon_0]$ and $D_0=\{x\in D:|x-x_0|>\varepsilon_0,\ \operatorname{dist}(x,\partial D)>\varepsilon_0\}$. Define

$$
G_\varepsilon(x)=\left\{\frac{L_{x,\bar r}(\tau)}{\bar r}\le\widehat\gamma^2(\log\bar r)^2\text{ for every }r\in[\varepsilon,\varepsilon_0]\right\},
$$

$$
G'_\varepsilon(x)=G_\varepsilon(x)\cap\left\{\left|\sqrt{L_{x,\varepsilon}(\tau)/\varepsilon}-\gamma\log(1/\varepsilon)\right|\le M\sqrt{|\log\varepsilon|}\right\}.
$$

The truncated flat measure $\widetilde\nu_\varepsilon^\gamma(dx,dt)$ is $\nu_\varepsilon^\gamma(dx,dt)$ multiplied by $\mathbf 1_{D_0}(x)\mathbf 1_{G_\varepsilon(x)}$; the truncated exponential measure $\widetilde\mu_\varepsilon^\gamma(dx)$ is $\mu_\varepsilon^\gamma(dx)$ multiplied by $\mathbf 1_{D_0}(x)\mathbf 1_{G'_\varepsilon(x)}$.

## Depends on

- [Jego’s Brownian multiplicative chaos approximations](jego-brownian-multiplicative-chaos-measure.md)
- [Joint continuity of planar Brownian circle local times](jego-circle-local-time-continuity.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [The distance to a set is 1-Lipschitz](../../../Topology/metric-spaces/distance-to-a-set.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

None.

## Sources

- A. Jego, *Planar Brownian motion and Gaussian multiplicative chaos*, Ann. Probab. 48 (2020), 1597–1643, <https://doi.org/10.1214/19-AOP1399>; locators in the [author version](https://arxiv.org/abs/1812.01903v2), end of §2.3, (2.12)–(2.15), p. 14. The terminal window (2.14) belongs to the exponential measure only.
